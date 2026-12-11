import Target

open Set

private theorem largestGap {S : Set ℕ} (hS : IsNumSet S) (hproper : IsProper S) :
    IsGreatest Sᶜ (frob S) := by
  have hne : Sᶜ.Nonempty := by
    by_contra h
    apply hproper
    ext n
    simp only [mem_univ, iff_true]
    by_contra hn
    exact h ⟨n, hn⟩
  exact hne.isGreatest_csSup hS.2

private theorem largestGap_pf {S : Set ℕ} (hS : IsNumSet S) (hproper : IsProper S) :
    frob S ∈ PF S := by
  have h := largestGap hS hproper
  refine ⟨h.1, ?_⟩
  intro s _ hs
  by_contra hn
  have hle := h.2 hn
  omega

private theorem symmetric_pf {S : Set ℕ} (hs : IsSymNumSet S) : PF S = {frob S} := by
  have hF := largestGap hs.1 hs.2.1
  ext f
  constructor
  · intro hf
    have hgap : f ∉ S := hf.1
    have hfF : f ≤ frob S := hF.2 hgap
    change f = frob S
    by_contra he
    have hpos : frob S - f ≠ 0 := by omega
    have hm : frob S - f ∈ S := by
      by_contra hc
      exact hgap ((hs.2.2 f hfF).mpr hc)
    apply hF.1
    simpa [Nat.add_sub_of_le hfF] using hf.2 _ hm hpos
  · rintro (rfl : f = frob S)
    exact largestGap_pf hs.1 hs.2.1

private theorem symmetric_genus {S : Set ℕ} (hs : IsSymNumSet S) :
    2 * genus S = frob S + 1 := by
  classical
  let F := frob S
  let I := Finset.range (F + 1)
  let gaps := I.filter (fun n => n ∉ S)
  let members := I.filter (fun n => n ∈ S)
  have hF := largestGap hs.1 hs.2.1
  have hg : genus S = gaps.card := by
    unfold genus
    rw [← Set.ncard_coe_finset]
    congr 1
    ext n
    constructor
    · intro hn
      have hle := hF.2 hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hn⟩
    · intro hn
      exact (Finset.mem_filter.mp hn).2
  have hab : members.card = gaps.card := by
    refine Finset.card_bij (fun n _ => F - n) ?_ ?_ ?_
    · intro n hn
      obtain ⟨hr, hm⟩ := Finset.mem_filter.mp hn
      have hle : n ≤ F := by have := Finset.mem_range.mp hr; omega
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), (hs.2.2 n hle).mp hm⟩
    · intro m hm n hn he
      have hm' := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
      have hn' := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
      omega
    · intro n hn
      obtain ⟨hr, hgap⟩ := Finset.mem_filter.mp hn
      have hle : n ≤ F := by have := Finset.mem_range.mp hr; omega
      have hrefl : F - (F - n) = n := by omega
      have hm : F - n ∈ S := by
        apply (hs.2.2 (F - n) (Nat.sub_le _ _)).mpr
        rwa [hrefl]
      exact ⟨F - n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm⟩, hrefl⟩
  have hsum : members.card + gaps.card = F + 1 := by
    simpa [members, gaps, I] using
      (Finset.card_filter_add_card_filter_not (s := I) (p := fun n => n ∈ S))
  rw [hg]
  change 2 * gaps.card = F + 1
  omega

private theorem phi_eq_of_no_deletions {S : Set ℕ} (hD : delSet S = ∅) : phi S = S := by
  ext n
  simp [phi, phiGaps, hD]

private theorem no_deletions_of_fixed {S : Set ℕ} (hS : IsNumSet S) (hproper : IsProper S)
    (hfix : phi S = S) : delSet S = ∅ := by
  classical
  have hF := largestGap hS hproper
  have hFpos : 0 < frob S := by
    apply Nat.pos_of_ne_zero
    intro he
    exact hF.1 (he ▸ hS.1)
  have hmem : frob S ∈ phiGaps S := by
    have hn : frob S ∉ phi S := by rw [hfix]; exact hF.1
    simpa [phi] using hn
  obtain ⟨r, hr, _, he⟩ := hmem
  have hrle : r ≤ frob S := hF.2 hr
  have hre : r = frob S := by omega
  subst r
  have hzero : {d | d ∈ delSet S ∧ d < frob S}.ncard = 0 := by omega
  have hfinite : {d | d ∈ delSet S ∧ d < frob S}.Finite :=
    hS.2.subset (fun d hd => hd.1.1.1)
  have hemp : {d | d ∈ delSet S ∧ d < frob S} = ∅ :=
    (Set.ncard_eq_zero hfinite).mp hzero
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro d hd
  have hdle : d ≤ frob S := hF.2 hd.1.1
  have hdneq : d ≠ frob S := hd.2
  have hdm : d ∈ {d | d ∈ delSet S ∧ d < frob S} := ⟨hd, lt_of_le_of_ne hdle hdneq⟩
  rw [hemp] at hdm
  exact hdm

private theorem symmetric_of_no_deletions {S : Set ℕ} (hS : IsNumSemigroup S)
    (hproper : IsProper S) (hD : delSet S = ∅) : IsSymNumSet S := by
  classical
  have hF := largestGap hS.1 hproper
  refine ⟨hS.1, hproper, ?_⟩
  intro a ha
  constructor
  · intro hm hm'
    have hn := hS.2 a hm (frob S - a) hm'
    exact hF.1 (by simpa [Nat.add_sub_of_le ha] using hn)
  · intro hm
    by_contra hn
    let B : Set ℕ := {b | b ∉ S ∧ ∃ s ∈ S, b = a + s}
    have hB : B.Nonempty := ⟨a, hn, 0, hS.1.1, by simp⟩
    have hfin : B.Finite := hS.1.2.subset (fun _ h => h.1)
    let b := sSup B
    have hb := hB.isGreatest_csSup hfin
    have hf : b ∈ PF S := by
      refine ⟨hb.1.1, ?_⟩
      intro s hs hs0
      by_contra hgap
      obtain ⟨u, hu, he⟩ := hb.1.2
      change b = a + u at he
      have hbs : b + s ∈ B :=
        ⟨hgap, u+s, hS.2 u hu s hs, by rw [he, add_assoc]⟩
      have hle := hb.2 hbs
      change b + s ≤ b at hle
      omega
    have he : b = frob S := by
      by_contra hne
      have hd : b ∈ delSet S := ⟨hf, hne⟩
      rw [hD] at hd
      exact hd
    obtain ⟨t, ht, heq⟩ := hb.1.2
    have hsub : frob S - a = t := by omega
    exact hm (hsub.symm ▸ ht)

theorem wishpool_solution : wishpool_target_prop := by
  have hsymmetric (S : Set ℕ) (hs : IsSymNumSet S) : phi S = S :=
    phi_eq_of_no_deletions (by simp [delSet, symmetric_pf hs])
  constructor
  · intro S hS hs
    refine ⟨⟨hS, hs.2.1, ?_⟩, hsymmetric S hs⟩
    rw [typ, symmetric_pf hs, Set.ncard_singleton]
    exact symmetric_genus hs
  · intro S hS hproper
    exact ⟨fun hfix => symmetric_of_no_deletions hS hproper
      (no_deletions_of_fixed hS.1 hproper hfix), hsymmetric S⟩
