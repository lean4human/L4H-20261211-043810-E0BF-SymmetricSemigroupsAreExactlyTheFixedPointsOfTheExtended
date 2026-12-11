import Mathlib

-- Source §1: a numerical set is a cofinite subset of ℕ₀ containing 0.
def IsNumSet (U : Set ℕ) : Prop := 0 ∈ U ∧ (Uᶜ).Finite

-- Source §1: a numerical semigroup is a numerical set closed under addition.
def IsNumSemigroup (S : Set ℕ) : Prop := IsNumSet S ∧ ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S

-- Source §1: proper means U ≠ ℕ₀.
def IsProper (U : Set ℕ) : Prop := U ≠ Set.univ

-- Source §1: genus g(U) = |G(U)|, G(U) = ℕ₀ \ U.
noncomputable def genus (U : Set ℕ) : ℕ := (Uᶜ).ncard

-- Source §1: Frobenius number F(U) = max G(U).
noncomputable def frob (U : Set ℕ) : ℕ := sSup (Uᶜ)

-- Source §1: PF(S) = {f ∈ G(S) : f + s ∈ S for every s ∈ S \ {0}}.
def PF (S : Set ℕ) : Set ℕ := {f | f ∉ S ∧ ∀ s ∈ S, s ≠ 0 → f + s ∈ S}

-- Source §1: type t(S) = |PF(S)|.
noncomputable def typ (S : Set ℕ) : ℕ := (PF S).ncard

-- Source §1: proper numerical semigroup with 2 g(S) = F(S) + t(S).
def IsAlmostSymmetric (S : Set ℕ) : Prop :=
  IsNumSemigroup S ∧ IsProper S ∧ 2 * genus S = frob S + typ S

-- Source §1: deleted labels D(S) = PF(S) \ {F(S)}.
def delSet (S : Set ℕ) : Set ℕ := PF S \ {frob S}

-- Source eq. (1): G(Φ(S)) = {r - |{d ∈ D(S) : d < r}| : r ∈ G(S) \ D(S)}.
-- (The ℕ subtraction never truncates: the counted d satisfy 1 ≤ d < r.)
def phiGaps (S : Set ℕ) : Set ℕ :=
  {n | ∃ r, r ∉ S ∧ r ∉ delSet S ∧ n = r - {d | d ∈ delSet S ∧ d < r}.ncard}

-- Source §1: Φ(S) (extended to every proper numerical semigroup) is the
-- numerical set with gap set (1).
def phi (S : Set ℕ) : Set ℕ := (phiGaps S)ᶜ

-- Source §1: a proper numerical set U is symmetric if exactly one of a, F(U) - a
-- belongs to U for every integer 0 ≤ a ≤ F(U).
def IsSymNumSet (U : Set ℕ) : Prop :=
  IsNumSet U ∧ IsProper U ∧ ∀ a, a ≤ frob U → (a ∈ U ↔ frob U - a ∉ U)

def wishpool_target_prop : Prop :=
  (∀ S : Set ℕ, IsNumSemigroup S → IsSymNumSet S → IsAlmostSymmetric S ∧ phi S = S) ∧
  (∀ S : Set ℕ, IsNumSemigroup S → IsProper S → (phi S = S ↔ IsSymNumSet S))
