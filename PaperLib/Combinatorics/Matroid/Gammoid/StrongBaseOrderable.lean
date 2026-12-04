module

public import PaperLib.Combinatorics.Matroid.Gammoid.Defs
public import PaperLib.Combinatorics.MatroidColoring.BaseOrderable
public import PaperLib.Combinatorics.StructuralDecomposition.TutteExcludedMinor

/-!
# Brualdi's Theorem for Gammoids and Non-Gammoidity of $M(K_4)$

This module bridges `Matroid.IsStronglyBaseOrderable` (from
`PaperLib.Combinatorics.MatroidColoring.BaseOrderable`) to the symmetric-difference exchange
formulation (`PaperLib.Matroid.isStronglyBaseOrderable_iff_bijOn_sdiff`), adds dual-equivalence
and isomorphic-minor closure (`PaperLib.Matroid.isStronglyBaseOrderable_dual_iff`,
`PaperLib.Matroid.IsStronglyBaseOrderable.of_hasIsoMinor`), proves **Brualdi's theorem** that
finite transversal matroids and gammoids are strongly base-orderable, and deduces that the graphic
cycle matroid $M(K_4)$ is not a gammoid (nor an isomorphic minor of any gammoid) under standard
Lean axioms.

## Main results

- `PaperLib.Matroid.isStronglyBaseOrderable_iff_bijOn_sdiff`: equivalence between
  `Matroid.IsStronglyBaseOrderable` and subset-exchange on `B₁ \ B₂ → B₂ \ B₁`.
- `PaperLib.Matroid.isStronglyBaseOrderable_dual_iff`,
  `PaperLib.Matroid.IsStronglyBaseOrderable.of_hasIsoMinor`: duality equivalence and
  isomorphic-minor closure.
- `PaperLib.Matroid.isStronglyBaseOrderable_transversalMatroid`,
  `PaperLib.Matroid.IsGammoid.isStronglyBaseOrderable`: Brualdi's theorem for finite transversal
  matroids and gammoids.
- `PaperLib.Matroid.not_isGammoid_cycleMatroidK4`,
  `PaperLib.Matroid.IsGammoid.not_isIso_cycleMatroidK4_of_isMinor`,
  `PaperLib.Matroid.IsGammoid.not_hasIsoMinor_cycleMatroidK4`: non-gammoidity of $M(K_4)$.

## References

- R. A. Brualdi, *Comments on bases in dependence structures*, Bulletin of the Australian
  Mathematical Society (1969), `doi:10.1017/s000497270004140x`.
- J. H. Mason, *On a Class of Matroids Arising From Paths in Graphs*, Proceedings of the London
  Mathematical Society, s3-25(1) (1972), 55–74, `doi:10.1112/plms/s3-25.1.55`.
- A. W. Ingleton and M. J. Piff, *Gammoids and transversal matroids*, Journal of Combinatorial
  Theory, Series B, 15(1) (1973), 51–68, `doi:10.1016/0095-8956(73)90031-2`.
- J. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press (2011),
  `doi:10.1093/acprof:oso/9780198566946.001.0001`.
-/

public section

open Set Function

namespace PaperLib.Matroid

open _root_.Matroid

/-! ### 1. Symmetric-Difference Bridge, Duality Equivalence, and Iso-Minor Closure -/

section Bridge

variable {α β : Type*} {M : Matroid α} {N : Matroid β}

/-- Symmetric-difference characterization of `Matroid.IsStronglyBaseOrderable`: `M` is strongly
base-orderable if and only if for any two bases `B₁` and `B₂` of `M`, there exists a bijection
`f : B₁ \ B₂ → B₂ \ B₁` such that `(B₁ \ X) ∪ f '' X` is a base of `M` for all
`X ⊆ B₁ \ B₂`. -/
theorem isStronglyBaseOrderable_iff_bijOn_sdiff (M : Matroid α) :
    M.IsStronglyBaseOrderable ↔
      ∀ ⦃B₁ B₂ : Set α⦄, M.IsBase B₁ → M.IsBase B₂ →
        ∃ f : α → α, BijOn f (B₁ \ B₂) (B₂ \ B₁) ∧
          ∀ ⦃X : Set α⦄, X ⊆ B₁ \ B₂ → M.IsBase ((B₁ \ X) ∪ f '' X) := by
  classical
  refine ⟨fun hM B₁ B₂ hB₁ hB₂ ↦ ?_, fun h B₁ B₂ hB₁ hB₂ ↦ ?_⟩
  · obtain ⟨φ, hbij, hid, hexch⟩ := hM.exists_bijOn_id_inter hB₁ hB₂
    refine ⟨φ, ⟨fun x ⟨hx₁, hx₂⟩ ↦ ⟨hbij.mapsTo hx₁, fun hφx₁ ↦
        hx₂ (hbij.injOn hφx₁ hx₁ (hid (φ x) ⟨hφx₁, hbij.mapsTo hx₁⟩) ▸ hbij.mapsTo hx₁)⟩,
      hbij.injOn.mono sdiff_subset, fun y ⟨hy₂, hy₁⟩ ↦ ?_⟩, fun X hX ↦
      hexch X (hX.trans sdiff_subset)⟩
    obtain ⟨x, hx₁, rfl⟩ := hbij.surjOn hy₂
    exact ⟨x, ⟨hx₁, fun hx₂ ↦ hy₁ ((hid x ⟨hx₁, hx₂⟩).symm ▸ hx₁)⟩, rfl⟩
  · obtain ⟨f, hbij, hexch⟩ := h hB₁ hB₂
    let φ : α → α := fun a ↦ if a ∈ B₁ \ B₂ then f a else a
    have hφ_sdiff : ∀ {a}, a ∈ B₁ \ B₂ → φ a = f a := fun ha ↦ ite_eq_left ha
    have hφ_inter : ∀ {a}, a ∉ B₁ \ B₂ → φ a = a := fun ha ↦ ite_eq_right ha
    have hbijφ : BijOn φ B₁ B₂ := by
      refine ⟨fun a ha₁ ↦ ?_, fun a₁ ha₁ a₂ ha₂ heq ↦ ?_, fun b hb₂ ↦ ?_⟩
      · by_cases ha₂ : a ∈ B₂
        · rwa [hφ_inter (fun h' ↦ h'.2 ha₂)]
        · rw [hφ_sdiff ⟨ha₁, ha₂⟩]; exact (hbij.mapsTo ⟨ha₁, ha₂⟩).1
      · by_cases h1 : a₁ ∈ B₂ <;> by_cases h2 : a₂ ∈ B₂
        · rwa [hφ_inter (fun h' ↦ h'.2 h1), hφ_inter (fun h' ↦ h'.2 h2)] at heq
        · rw [hφ_inter (fun h' ↦ h'.2 h1), hφ_sdiff ⟨ha₂, h2⟩] at heq
          exact ((hbij.mapsTo ⟨ha₂, h2⟩).2 (heq ▸ ha₁)).elim
        · rw [hφ_sdiff ⟨ha₁, h1⟩, hφ_inter (fun h' ↦ h'.2 h2)] at heq
          exact ((hbij.mapsTo ⟨ha₁, h1⟩).2 (heq.symm ▸ ha₂)).elim
        · rw [hφ_sdiff ⟨ha₁, h1⟩, hφ_sdiff ⟨ha₂, h2⟩] at heq
          exact hbij.injOn ⟨ha₁, h1⟩ ⟨ha₂, h2⟩ heq
      · by_cases hb₁ : b ∈ B₁
        · exact ⟨b, hb₁, hφ_inter (fun h' ↦ h'.2 hb₂)⟩
        · obtain ⟨a, ha, rfl⟩ := hbij.surjOn ⟨hb₂, hb₁⟩
          exact ⟨a, ha.1, hφ_sdiff ha⟩
    refine ⟨φ, hbijφ, fun X hX ↦ ?_⟩
    have hEq : (B₁ \ X) ∪ φ '' X = (B₁ \ (X \ B₂)) ∪ f '' (X \ B₂) := by
      ext z; constructor
      · rintro (⟨hz₁, hzX⟩ | ⟨x, hxX, rfl⟩)
        · exact Or.inl ⟨hz₁, fun hx' ↦ hzX hx'.1⟩
        · by_cases hx₂ : x ∈ B₂
          · rw [hφ_inter (fun h' ↦ h'.2 hx₂)]; exact Or.inl ⟨hX hxX, fun hx' ↦ hx'.2 hx₂⟩
          · rw [hφ_sdiff ⟨hX hxX, hx₂⟩]; exact Or.inr ⟨x, ⟨hxX, hx₂⟩, rfl⟩
      · rintro (⟨hz₁, hzX'⟩ | ⟨x, hxX', rfl⟩)
        · by_cases hzX : z ∈ X
          · have hz₂ : z ∈ B₂ := by_contra fun hn ↦ hzX' ⟨hzX, hn⟩
            exact Or.inr ⟨z, hzX, hφ_inter (fun h' ↦ h'.2 hz₂)⟩
          · exact Or.inl ⟨hz₁, hzX⟩
        · exact Or.inr ⟨x, hxX'.1, hφ_sdiff ⟨hX hxX'.1, hxX'.2⟩⟩
    rw [hEq]; exact hexch (sdiff_subset_sdiff_left hX)

/-- A matroid is strongly base-orderable if and only if its dual is strongly base-orderable. -/
@[simp] theorem isStronglyBaseOrderable_dual_iff :
    M✶.IsStronglyBaseOrderable ↔ M.IsStronglyBaseOrderable :=
  ⟨fun h ↦ by simpa using h.dual, fun h ↦ h.dual⟩

/-- Every isomorphic minor of a strongly base-orderable matroid is strongly base-orderable. -/
theorem IsStronglyBaseOrderable.of_hasIsoMinor (hM : M.IsStronglyBaseOrderable)
    (hmin : M.HasIsoMinor N) : N.IsStronglyBaseOrderable :=
  let ⟨_, hM₁, hIso⟩ := hmin; hIso.isStronglyBaseOrderable_iff.mp (hM.minor hM₁)

end Bridge

/-! ### 2. Brualdi's Theorem for Finite Transversal Matroids and Gammoids -/

section Brualdi

private noncomputable def matchingInv {α ι : Type*} {E B : Set α} (hBE : B ⊆ E)
    (g : B → ι) (hg : Injective g) : Equiv.Perm (↑E ⊕ ι) := by
  classical
  let f : ↑E ⊕ ι → ↑E ⊕ ι := fun
    | Sum.inl x => if hx : x.1 ∈ B then Sum.inr (g ⟨x.1, hx⟩) else Sum.inl x
    | Sum.inr i =>
      if hi : ∃ x : B, g x = i then Sum.inl ⟨hi.choose.1, hBE hi.choose.2⟩ else Sum.inr i
  have hinv : Involutive f := fun
    | Sum.inl x => by
      by_cases hx : x.1 ∈ B
      · have hex : ∃ y : B, g y = g ⟨x.1, hx⟩ := ⟨⟨x.1, hx⟩, rfl⟩
        have hch : (hex.choose : α) = x.1 := congrArg Subtype.val (hg hex.choose_spec)
        dsimp only [f]; rw [dite_eq_left hx]; dsimp only; rw [dite_eq_left hex]
        exact congrArg Sum.inl (Subtype.ext hch)
      · dsimp only [f]; rw [dite_eq_right hx]; dsimp only; rw [dite_eq_right hx]
    | Sum.inr i => by
      by_cases hi : ∃ x : B, g x = i
      · dsimp only [f]; rw [dite_eq_left hi]; dsimp only
        rw [dite_eq_left hi.choose.2, hi.choose_spec]
      · dsimp only [f]; rw [dite_eq_right hi]; dsimp only; rw [dite_eq_right hi]
  exact ⟨f, f, hinv, hinv⟩

private lemma matchingInv_inl_of_mem {α ι : Type*} {E B : Set α} (hBE : B ⊆ E)
    (g : B → ι) (hg : Injective g) {x : ↑E} (hx : x.1 ∈ B) :
    matchingInv hBE g hg (Sum.inl x) = Sum.inr (g ⟨x.1, hx⟩) := by
  classical simp [matchingInv, hx]

private lemma matchingInv_inl_of_notMem {α ι : Type*} {E B : Set α} (hBE : B ⊆ E)
    (g : B → ι) (hg : Injective g) {x : ↑E} (hx : x.1 ∉ B) :
    matchingInv hBE g hg (Sum.inl x) = Sum.inl x := by
  classical simp [matchingInv, hx]

private lemma matchingInv_mul_self {α ι : Type*} {E B : Set α} (hBE : B ⊆ E)
    (g : B → ι) (hg : Injective g) :
    matchingInv hBE g hg * matchingInv hBE g hg = 1 :=
  Equiv.Perm.ext fun w ↦ (matchingInv hBE g hg).right_inv w

private lemma involutive_zpow_conj_eq {W : Type*} {τ₁ τ₂ : Equiv.Perm W}
    (h₁ : τ₁ * τ₁ = 1) (h₂ : τ₂ * τ₂ = 1) {w : W} (hw : τ₂ w = w) (n : ℤ) :
    let ρ : Equiv.Perm W := τ₂ * τ₁
    τ₂ ((ρ ^ n) w) = (ρ ^ (-n)) w ∧ τ₁ ((ρ ^ n) w) = (ρ ^ (-(n + 1))) w := by
  intro ρ
  have hτ₁_inv : τ₁⁻¹ = τ₁ := inv_eq_of_mul_eq_one_right h₁
  have hτ₂_inv : τ₂⁻¹ = τ₂ := inv_eq_of_mul_eq_one_right h₂
  have hconj : τ₂ * ρ * τ₂⁻¹ = ρ⁻¹ := by
    change τ₂ * (τ₂ * τ₁) * τ₂⁻¹ = (τ₂ * τ₁)⁻¹
    rw [hτ₂_inv, ← mul_assoc τ₂ τ₂ τ₁, h₂, one_mul, mul_inv_rev, hτ₁_inv, hτ₂_inv]
  have h2_all : ∀ m : ℤ, τ₂ ((ρ ^ m) w) = (ρ ^ (-m)) w := fun m ↦ by
    have hpow : τ₂ * ρ ^ m * τ₂⁻¹ = ρ⁻¹ ^ m :=
      ((MulAut.conj τ₂).toMonoidHom.map_zpow ρ m).trans (congrArg (· ^ m) hconj)
    simpa only [Equiv.Perm.mul_apply, hτ₂_inv, hw, inv_zpow, zpow_neg] using
      Equiv.Perm.ext_iff.mp hpow w
  refine ⟨h2_all n, τ₂.injective ?_⟩
  have h1n : τ₂ (τ₁ ((ρ ^ n) w)) = (ρ ^ (n + 1)) w := by
    rw [show τ₂ (τ₁ ((ρ ^ n) w)) = (ρ * ρ ^ n) w from rfl, add_comm, zpow_one_add]
  have h2neg : τ₂ ((ρ ^ (-(n + 1))) w) = (ρ ^ (n + 1)) w := by
    simpa only [neg_neg] using h2_all (-(n + 1))
  exact h1n.trans h2neg.symm

private lemma odd_dvd_two_mul_add_one_unique {L k₁ k₂ : ℕ} (hodd : Odd L)
    (hk₁ : k₁ < L) (hk₂ : k₂ < L) (hd₁ : L ∣ 2 * k₁ + 1) (hd₂ : L ∣ 2 * k₂ + 1) :
    k₁ = k₂ := by
  have aux : ∀ a b, a < b → b < L → L ∣ 2 * a + 1 → L ∣ 2 * b + 1 → False := by
    intro a b hab hb ha_d hb_d
    have hsub : L ∣ 2 * (b - a) := by
      rw [show 2 * (b - a) = (2 * b + 1) - (2 * a + 1) by omega]; exact Nat.dvd_sub hb_d ha_d
    have hle := Nat.le_of_dvd (by omega) (hodd.coprime_two_right.dvd_of_dvd_mul_left hsub)
    omega
  rcases lt_trichotomy k₁ k₂ with h | rfl | h
  · exact (aux k₁ k₂ h hk₂ hd₁ hd₂).elim
  · rfl
  · exact (aux k₂ k₁ h hk₁ hd₂ hd₁).elim

private def projGround {α ι : Type*} (E : Set α) (U : Set (↑E ⊕ ι)) : Set α :=
  {e | ∃ he : e ∈ E, (Sum.inl ⟨e, he⟩ : ↑E ⊕ ι) ∈ U}

/-- **Brualdi's theorem for finite transversal matroids**: if `ι` is finite and `E : Set α` is
finite, then `transversalMatroid E A` is strongly base-orderable. -/
theorem isStronglyBaseOrderable_transversalMatroid {α ι : Type*} [Finite ι] {E : Set α}
    (hE : E.Finite) (A : ι → Set α) :
    (transversalMatroid E A).IsStronglyBaseOrderable := by
  classical
  have : Finite ↑E := hE.to_subtype
  rw [isStronglyBaseOrderable_iff_bijOn_sdiff]
  intro B₁ B₂ hB₁ hB₂
  have hB₁E : B₁ ⊆ E := hB₁.subset_ground
  have hB₂E : B₂ ⊆ E := hB₂.subset_ground
  obtain ⟨_, g₁, hg₁_inj, hg₁_mem⟩ := transversalMatroid_indep_iff.mp hB₁.indep
  obtain ⟨_, g₂, hg₂_inj, hg₂_mem⟩ := transversalMatroid_indep_iff.mp hB₂.indep
  let W := ↑E ⊕ ι
  let τ₁ : Equiv.Perm W := matchingInv hB₁E g₁ hg₁_inj
  let τ₂ : Equiv.Perm W := matchingInv hB₂E g₂ hg₂_inj
  have hτ₁_sq : τ₁ * τ₁ = 1 := matchingInv_mul_self hB₁E g₁ hg₁_inj
  have hτ₂_sq : τ₂ * τ₂ = 1 := matchingInv_mul_self hB₂E g₂ hg₂_inj
  let ρ : Equiv.Perm W := τ₂ * τ₁
  have hpart_eq : ∀ P : Set α,
      (B₁ \ P) ∪ (B₂ ∩ P) = (B₁ \ ((B₁ \ B₂) ∩ P)) ∪ ((B₂ \ B₁) ∩ P) := fun P ↦ by
    ext a; by_cases haP : a ∈ P <;> by_cases ha1 : a ∈ B₁ <;> by_cases ha2 : a ∈ B₂ <;>
      simp [haP, ha1, ha2]
  have hinv_indep : ∀ {U : Set W}, (∀ z ∈ U, τ₁ z ∈ U ∧ τ₂ z ∈ U) →
      (transversalMatroid E A).IsBase ((B₁ \ projGround E U) ∪ (B₂ ∩ projGround E U)) ∧
      (transversalMatroid E A).IsBase ((B₂ \ projGround E U) ∪ (B₁ ∩ projGround E U)) ∧
        ((B₁ \ B₂) ∩ projGround E U).ncard = ((B₂ \ B₁) ∩ projGround E U).ncard := by
    intro U hU
    have hind_of : ∀ (C₁ C₂ : Set α) (hC₁ : C₁ ⊆ E) (hC₂ : C₂ ⊆ E)
        (k₁ : C₁ → ι) (hk₁_inj : Injective k₁), (∀ x : C₁, x.1 ∈ A (k₁ x)) →
        ∀ (k₂ : C₂ → ι) (hk₂_inj : Injective k₂), (∀ x : C₂, x.1 ∈ A (k₂ x)) →
        (∀ z ∈ U, matchingInv hC₁ k₁ hk₁_inj z ∈ U ∧ matchingInv hC₂ k₂ hk₂_inj z ∈ U) →
        (transversalMatroid E A).Indep ((C₁ \ projGround E U) ∪ (C₂ ∩ projGround E U)) := by
      intro C₁ C₂ hC₁ hC₂ k₁ hk₁_inj hk₁_mem k₂ hk₂_inj hk₂_mem hU'
      let σ₁ := matchingInv hC₁ k₁ hk₁_inj
      let J : Set α := (C₁ \ projGround E U) ∪ (C₂ ∩ projGround E U)
      have hJE : J ⊆ E := union_subset (sdiff_subset.trans hC₁) (inter_subset_left.trans hC₂)
      rw [transversalMatroid_indep_iff]
      refine ⟨hJE, ?_⟩
      let h : J → ι := fun x ↦
        if hxU : (Sum.inl ⟨x.1, hJE x.2⟩ : W) ∈ U then
          k₂ ⟨x.1, (x.2.resolve_left fun h1 ↦ h1.2 ⟨hJE x.2, hxU⟩).1⟩
        else k₁ ⟨x.1, (x.2.resolve_right fun ⟨_, _, h2⟩ ↦ hxU h2).1⟩
      have hcross : ∀ {a b : J}, (Sum.inl ⟨a.1, hJE a.2⟩ : W) ∈ U →
          (Sum.inl ⟨b.1, hJE b.2⟩ : W) ∉ U → h a = h b → False := by
        intro a b haU hbU hab
        simp only [h, haU, hbU, ↓reduceDIte] at hab
        have haC₂ : a.1 ∈ C₂ := (a.2.resolve_left fun h1 ↦ h1.2 ⟨hJE a.2, haU⟩).1
        have hbC₁ : b.1 ∈ C₁ := (b.2.resolve_right fun ⟨_, _, h2⟩ ↦ hbU h2).1
        have hm_inr : (Sum.inr (k₂ ⟨a.1, haC₂⟩) : W) ∈ U := by
          have := (hU' _ haU).2; rwa [matchingInv_inl_of_mem hC₂ k₂ hk₂_inj haC₂] at this
        rw [hab] at hm_inr
        have hm_inl : σ₁ (Sum.inr (k₁ ⟨b.1, hbC₁⟩)) ∈ U := (hU' _ hm_inr).1
        have hinv₁ : σ₁ (Sum.inr (k₁ ⟨b.1, hbC₁⟩)) = Sum.inl ⟨b.1, hJE b.2⟩ := by
          rw [← matchingInv_inl_of_mem hC₁ k₁ hk₁_inj (x := ⟨b.1, hJE b.2⟩) hbC₁]
          exact Equiv.Perm.ext_iff.mp (matchingInv_mul_self hC₁ k₁ hk₁_inj) _
        exact hbU (hinv₁ ▸ hm_inl)
      refine ⟨h, fun x₁ x₂ hh ↦ ?_, fun x ↦ ?_⟩
      · by_cases hx₁U : (Sum.inl ⟨x₁.1, hJE x₁.2⟩ : W) ∈ U <;>
          by_cases hx₂U : (Sum.inl ⟨x₂.1, hJE x₂.2⟩ : W) ∈ U
        · simp only [h, hx₁U, hx₂U, ↓reduceDIte] at hh
          exact Subtype.ext (Subtype.mk.inj (hk₂_inj hh))
        · exact (hcross hx₁U hx₂U hh).elim
        · exact (hcross hx₂U hx₁U hh.symm).elim
        · simp only [h, hx₁U, hx₂U, ↓reduceDIte] at hh
          exact Subtype.ext (Subtype.mk.inj (hk₁_inj hh))
      · by_cases hxU : (Sum.inl ⟨x.1, hJE x.2⟩ : W) ∈ U
        · simp only [h, hxU, ↓reduceDIte]; exact hk₂_mem _
        · simp only [h, hxU, ↓reduceDIte]; exact hk₁_mem _
    have hJ₁_ind := hind_of B₁ B₂ hB₁E hB₂E g₁ hg₁_inj hg₁_mem g₂ hg₂_inj hg₂_mem hU
    have hJ₂_ind := hind_of B₂ B₁ hB₂E hB₁E g₂ hg₂_inj hg₂_mem g₁ hg₁_inj hg₁_mem
      (fun z hz ↦ ⟨(hU z hz).2, (hU z hz).1⟩)
    let J₁ := (B₁ \ projGround E U) ∪ (B₂ ∩ projGround E U)
    let J₂ := (B₂ \ projGround E U) ∪ (B₁ ∩ projGround E U)
    have hJ₁_fin : J₁.Finite := hE.subset (Indep.subset_ground hJ₁_ind)
    have hJ₂_fin : J₂.Finite := hE.subset (Indep.subset_ground hJ₂_ind)
    have hB₁_fin : B₁.Finite := hE.subset hB₁E
    have hB₂_fin : B₂.Finite := hE.subset hB₂E
    have hJ₁_le : J₁.ncard ≤ (transversalMatroid E A).rank :=
      (Indep.rk_eq_ncard hJ₁_ind).symm.trans_le ((transversalMatroid E A).rk_le_rank J₁)
    have hJ₂_le : J₂.ncard ≤ (transversalMatroid E A).rank :=
      (Indep.rk_eq_ncard hJ₂_ind).symm.trans_le ((transversalMatroid E A).rk_le_rank J₂)
    have hB₁_rk : B₁.ncard = (transversalMatroid E A).rank := IsBase.ncard_eq_rank hB₁
    have hB₂_rk : B₂.ncard = (transversalMatroid E A).rank := IsBase.ncard_eq_rank hB₂
    have hsum_eq : J₁.ncard + J₂.ncard = B₁.ncard + B₂.ncard := by
      have hd₁ : Disjoint (B₁ \ projGround E U) (B₂ ∩ projGround E U) :=
        disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.2 hx2.2
      have hd₂ : Disjoint (B₂ \ projGround E U) (B₁ ∩ projGround E U) :=
        disjoint_left.mpr fun _ hx1 hx2 ↦ hx1.2 hx2.2
      have c1 := ncard_union_eq hd₁ (hB₁_fin.subset sdiff_subset) (hB₂_fin.subset inter_subset_left)
      have c2 := ncard_union_eq hd₂ (hB₂_fin.subset sdiff_subset) (hB₁_fin.subset inter_subset_left)
      have c3 := ncard_union_eq (disjoint_sdiff_inter (s := B₁) (t := projGround E U))
        (hB₁_fin.subset sdiff_subset) (hB₁_fin.subset inter_subset_left)
      have c4 := ncard_union_eq (disjoint_sdiff_inter (s := B₂) (t := projGround E U))
        (hB₂_fin.subset sdiff_subset) (hB₂_fin.subset inter_subset_left)
      rw [sdiff_union_inter] at c3 c4; change J₁.ncard = _ at c1; change J₂.ncard = _ at c2; omega
    have hJ₁_rk : J₁.ncard = (transversalMatroid E A).rank := by omega
    have hJ₂_rk : J₂.ncard = (transversalMatroid E A).rank := by omega
    have hbase_of : ∀ {J : Set α}, (transversalMatroid E A).Indep J → J.Finite →
        J.ncard = (transversalMatroid E A).rank → (transversalMatroid E A).IsBase J :=
      fun hJi hJf hJr ↦ Indep.isBase_of_forall_insert hJi fun e he hins ↦ by
        have hle := (Indep.rk_eq_ncard hins).symm.trans_le
          ((transversalMatroid E A).rk_le_rank (insert e _))
        rw [ncard_insert_of_notMem he.2 hJf, hJr] at hle; omega
    refine ⟨hbase_of hJ₁_ind hJ₁_fin hJ₁_rk, hbase_of hJ₂_ind hJ₂_fin hJ₂_rk, ?_⟩
    have hdisj₁ : Disjoint (B₁ \ ((B₁ \ B₂) ∩ projGround E U)) ((B₂ \ B₁) ∩ projGround E U) :=
      disjoint_left.mpr fun _ hx1 hx2 ↦ hx2.1.2 hx1.1
    have hc1 := ncard_union_eq hdisj₁ (hB₁_fin.subset sdiff_subset)
      (hB₂_fin.subset (inter_subset_left.trans sdiff_subset))
    rw [← hpart_eq (projGround E U)] at hc1
    change J₁.ncard = _ at hc1
    have hc2 := ncard_sdiff_add_ncard_of_subset
      (s := (B₁ \ B₂) ∩ projGround E U) (inter_subset_left.trans sdiff_subset) hB₁_fin
    omega
  have horb_inv : ∀ {w₀ : W}, τ₂ w₀ = w₀ →
      ∀ z, ρ.SameCycle w₀ z → ρ.SameCycle w₀ (τ₁ z) ∧ ρ.SameCycle w₀ (τ₂ z) := by
    intro w₀ hw₀ z ⟨n, hn⟩; subst hn
    obtain ⟨h2, h1⟩ := involutive_zpow_conj_eq hτ₁_sq hτ₂_sq hw₀ n
    exact ⟨⟨-(n + 1), h1.symm⟩, ⟨-n, h2.symm⟩⟩
  have horb_inv_symm : ∀ {w₀ : W}, τ₁ w₀ = w₀ →
      ∀ z, ρ.SameCycle w₀ z → ρ.SameCycle w₀ (τ₁ z) ∧ ρ.SameCycle w₀ (τ₂ z) := by
    intro w₀ hw₀ z hz
    have hρ_inv : ρ⁻¹ = τ₁ * τ₂ := by
      rw [show ρ = τ₂ * τ₁ from rfl, mul_inv_rev,
        inv_eq_of_mul_eq_one_right hτ₁_sq, inv_eq_of_mul_eq_one_right hτ₂_sq]
    obtain ⟨n, hn⟩ := (hρ_inv ▸ hz.inv : (τ₁ * τ₂).SameCycle w₀ z); subst hn
    obtain ⟨h1, h2⟩ := involutive_zpow_conj_eq hτ₂_sq hτ₁_sq hw₀ n
    have h1' : (τ₁ * τ₂).SameCycle w₀ (τ₁ (((τ₁ * τ₂) ^ n) w₀)) := ⟨-n, h1.symm⟩
    have h2' : (τ₁ * τ₂).SameCycle w₀ (τ₂ (((τ₁ * τ₂) ^ n) w₀)) := ⟨-(n + 1), h2.symm⟩
    rw [← hρ_inv, Equiv.Perm.sameCycle_inv] at h1' h2'; exact ⟨h1', h2'⟩
  have hdvd_period_of_fix₁ : ∀ {w₀ : W} (_ : τ₂ w₀ = w₀) (k : ℕ),
      τ₁ ((ρ ^ k) w₀) = (ρ ^ k) w₀ → Function.minimalPeriod ρ w₀ ∣ 2 * k + 1 := by
    intro w₀ hw₀ k hfix
    have h1 := (involutive_zpow_conj_eq hτ₁_sq hτ₂_sq hw₀ (k : ℤ)).2
    rw [zpow_natCast, hfix, ← zpow_natCast] at h1
    have hpow1 : (ρ ^ ((2 * k + 1 : ℕ) : ℤ)) w₀ = w₀ := by
      rw [show ((2 * k + 1 : ℕ) : ℤ) = ((k : ℤ) + 1) + (k : ℤ) by omega,
        zpow_add, Equiv.Perm.mul_apply, h1, ← Equiv.Perm.mul_apply, ← zpow_add,
        add_neg_cancel, zpow_zero, Equiv.Perm.one_apply]
    exact Function.IsPeriodicPt.minimalPeriod_dvd
      (by rwa [zpow_natCast, Equiv.Perm.coe_pow] at hpow1)
  have hdvd_period_of_fix₂ : ∀ {w₀ : W} (_ : τ₂ w₀ = w₀) (k : ℕ),
      τ₂ ((ρ ^ k) w₀) = (ρ ^ k) w₀ → Function.minimalPeriod ρ w₀ ∣ 2 * k := by
    intro w₀ hw₀ k hfix
    have h2 := (involutive_zpow_conj_eq hτ₁_sq hτ₂_sq hw₀ (k : ℤ)).1
    rw [zpow_natCast, hfix, ← zpow_natCast] at h2
    have hpow2 : (ρ ^ ((2 * k : ℕ) : ℤ)) w₀ = w₀ := by
      rw [show ((2 * k : ℕ) : ℤ) = (k : ℤ) + (k : ℤ) by omega,
        zpow_add, Equiv.Perm.mul_apply, h2, ← Equiv.Perm.mul_apply, ← zpow_add,
        add_neg_cancel, zpow_zero, Equiv.Perm.one_apply]
    exact Function.IsPeriodicPt.minimalPeriod_dvd
      (by rwa [zpow_natCast, Equiv.Perm.coe_pow] at hpow2)
  have hodd_of_dvd : ∀ {L k : ℕ}, L ∣ 2 * k + 1 → Odd L := fun {L k} ⟨q, hq⟩ ↦
    (Nat.even_or_odd L).elim (fun ⟨r, hr⟩ ↦ by
      have : 2 * k + 1 = 2 * (r * q) := by rw [hq, hr]; ring
      omega) id
  have huniq_pair : ∀ (x : α) (hx : x ∈ B₁ \ B₂), ∃! y : α, y ∈ B₂ \ B₁ ∧
      ∃ hyE : y ∈ E, ρ.SameCycle (Sum.inl ⟨x, hB₁E hx.1⟩) (Sum.inl ⟨y, hyE⟩) := by
    intro x hx
    let w₀ : W := Sum.inl ⟨x, hB₁E hx.1⟩
    have hw₀ : τ₂ w₀ = w₀ := matchingInv_inl_of_notMem hB₂E g₂ hg₂_inj hx.2
    let U₀ : Set W := {z | ρ.SameCycle w₀ z}
    have hncard_eq := (hinv_indep (U := U₀) (fun z hz ↦ horb_inv hw₀ z hz)).2.2
    have hpos : 0 < ((B₂ \ B₁) ∩ projGround E U₀).ncard := by
      have h1 : 0 < ((B₁ \ B₂) ∩ projGround E U₀).ncard :=
        (ncard_pos (hE.subset (inter_subset_left.trans (sdiff_subset.trans hB₁E)))).mpr
          ⟨x, hx, hB₁E hx.1, Equiv.Perm.SameCycle.refl ρ w₀⟩
      omega
    obtain ⟨y, hyB, hyE, hyc⟩ := nonempty_of_ncard_ne_zero (Nat.ne_of_gt hpos)
    refine ⟨y, ⟨hyB, hyE, hyc⟩, fun y' ⟨hy'B, hy'E, hy'c⟩ ↦ ?_⟩
    let L : ℕ := Function.minimalPeriod ρ w₀
    have hL_pos : 0 < L :=
      Function.minimalPeriod_pos_of_mem_periodicPts (ρ.injective.mem_periodicPts w₀)
    have hex_lt_L : ∀ z : W, ρ.SameCycle w₀ z → ∃ k < L, (ρ ^ k) w₀ = z := fun z hz ↦ by
      obtain ⟨m, rfl⟩ := hz.exists_nat_pow_eq
      exact ⟨m % L, Nat.mod_lt m hL_pos, by
        simp_rw [Equiv.Perm.coe_pow]; exact Function.iterate_mod_minimalPeriod_eq⟩
    obtain ⟨k₁, hk₁L, hk₁eq⟩ := hex_lt_L (Sum.inl ⟨y, hyE⟩) hyc
    obtain ⟨k₂, hk₂L, hk₂eq⟩ := hex_lt_L (Sum.inl ⟨y', hy'E⟩) hy'c
    have hd₁ := hdvd_period_of_fix₁ hw₀ k₁ (by
      rw [hk₁eq]; exact matchingInv_inl_of_notMem hB₁E g₁ hg₁_inj hyB.2)
    have hd₂ := hdvd_period_of_fix₁ hw₀ k₂ (by
      rw [hk₂eq]; exact matchingInv_inl_of_notMem hB₁E g₁ hg₁_inj hy'B.2)
    have hk_eq := odd_dvd_two_mul_add_one_unique (hodd_of_dvd hd₁) hk₁L hk₂L hd₁ hd₂
    exact (congrArg Subtype.val (Sum.inl.inj (hk₁eq.symm.trans (hk_eq ▸ hk₂eq)))).symm
  have huniq_src : ∀ (x₁ : α) (hx₁ : x₁ ∈ B₁ \ B₂) (x₂ : α) (hx₂ : x₂ ∈ B₁ \ B₂),
      ρ.SameCycle (Sum.inl ⟨x₁, hB₁E hx₁.1⟩) (Sum.inl ⟨x₂, hB₁E hx₂.1⟩) → x₁ = x₂ := by
    intro x₁ hx₁ x₂ hx₂ hsc
    let w₀ : W := Sum.inl ⟨x₁, hB₁E hx₁.1⟩
    have hw₀ : τ₂ w₀ = w₀ := matchingInv_inl_of_notMem hB₂E g₂ hg₂_inj hx₁.2
    obtain ⟨y, ⟨hyB, hyE, hyc⟩, _⟩ := huniq_pair x₁ hx₁
    let L : ℕ := Function.minimalPeriod ρ w₀
    have hL_pos : 0 < L :=
      Function.minimalPeriod_pos_of_mem_periodicPts (ρ.injective.mem_periodicPts w₀)
    obtain ⟨m₁, hm₁⟩ := hyc.exists_nat_pow_eq
    have hk₁eq : (ρ ^ (m₁ % L)) w₀ = Sum.inl ⟨y, hyE⟩ := by
      simp_rw [Equiv.Perm.coe_pow] at hm₁ ⊢; rw [Function.iterate_mod_minimalPeriod_eq, hm₁]
    have hodd_L := hodd_of_dvd (hdvd_period_of_fix₁ hw₀ (m₁ % L) (by
      rw [hk₁eq]; exact matchingInv_inl_of_notMem hB₁E g₁ hg₁_inj hyB.2))
    obtain ⟨m₂, hm₂⟩ := hsc.exists_nat_pow_eq
    have hk₂eq : (ρ ^ (m₂ % L)) w₀ = Sum.inl ⟨x₂, hB₁E hx₂.1⟩ := by
      simp_rw [Equiv.Perm.coe_pow] at hm₂ ⊢; rw [Function.iterate_mod_minimalPeriod_eq, hm₂]
    have hd_x₂ := hdvd_period_of_fix₂ hw₀ (m₂ % L) (by
      rw [hk₂eq]; exact matchingInv_inl_of_notMem hB₂E g₂ hg₂_inj hx₂.2)
    have hk₂0 : m₂ % L = 0 := Nat.eq_zero_of_dvd_of_lt
      (hodd_L.coprime_two_right.dvd_of_dvd_mul_left hd_x₂) (Nat.mod_lt m₂ hL_pos)
    rw [hk₂0, pow_zero, Equiv.Perm.one_apply] at hk₂eq
    exact congrArg Subtype.val (Sum.inl.inj hk₂eq)
  let f : α → α := fun x ↦ if hx : x ∈ B₁ \ B₂ then (huniq_pair x hx).choose else x
  have hf_spec : ∀ {x : α} (hx : x ∈ B₁ \ B₂), f x ∈ B₂ \ B₁ ∧ ∃ hyE : f x ∈ E,
      ρ.SameCycle (Sum.inl ⟨x, hB₁E hx.1⟩) (Sum.inl ⟨f x, hyE⟩) := fun {x} hx ↦ by
    rw [show f x = (huniq_pair x hx).choose from dite_eq_left hx]
    exact (huniq_pair x hx).choose_spec.1
  have hbij : BijOn f (B₁ \ B₂) (B₂ \ B₁) := by
    refine ⟨fun x hx ↦ (hf_spec hx).1, fun x₁ hx₁ x₂ hx₂ hfx ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨_, hy₁E, hc₁⟩ := hf_spec hx₁; obtain ⟨_, hy₂E, hc₂⟩ := hf_spec hx₂
      exact huniq_src x₁ hx₁ x₂ hx₂
        (hc₁.trans ((congrArg Sum.inl (Subtype.ext hfx) :
          (Sum.inl ⟨f x₁, hy₁E⟩ : W) = Sum.inl ⟨f x₂, hy₂E⟩) ▸ hc₂.symm))
    · let w₁ : W := Sum.inl ⟨y, hB₂E hy.1⟩
      let U₁ : Set W := {z | ρ.SameCycle w₁ z}
      have hncard_eq :=
        (hinv_indep (U := U₁) (fun z hz ↦ horb_inv_symm
          (matchingInv_inl_of_notMem hB₁E g₁ hg₁_inj hy.2) z hz)).2.2
      have hpos : 0 < ((B₁ \ B₂) ∩ projGround E U₁).ncard := by
        have h1 : 0 < ((B₂ \ B₁) ∩ projGround E U₁).ncard :=
          (ncard_pos (hE.subset (inter_subset_left.trans (sdiff_subset.trans hB₂E)))).mpr
            ⟨y, hy, hB₂E hy.1, Equiv.Perm.SameCycle.refl ρ w₁⟩
        omega
      obtain ⟨x, hxB, _, hxc⟩ := nonempty_of_ncard_ne_zero (Nat.ne_of_gt hpos)
      refine ⟨x, hxB, ?_⟩
      rw [show f x = (huniq_pair x hxB).choose from dite_eq_left hxB]
      exact ((huniq_pair x hxB).choose_spec.2 y ⟨hy, hB₂E hy.1, hxc.symm⟩).symm
  refine ⟨f, hbij, fun X hX ↦ ?_⟩
  let U_X : Set W := {z | ∃ (x : α) (hxX : x ∈ X), ρ.SameCycle (Sum.inl ⟨x, hB₁E (hX hxX).1⟩) z}
  have hUX_inv : ∀ z ∈ U_X, τ₁ z ∈ U_X ∧ τ₂ z ∈ U_X := by
    rintro z ⟨x, hxX, hsc⟩
    obtain ⟨h1, h2⟩ := horb_inv (matchingInv_inl_of_notMem hB₂E g₂ hg₂_inj (hX hxX).2) z hsc
    exact ⟨⟨x, hxX, h1⟩, ⟨x, hxX, h2⟩⟩
  have hbase_UX := (hinv_indep hUX_inv).1
  have hinter₁ : (B₁ \ B₂) ∩ projGround E U_X = X := by
    ext a; exact ⟨fun ⟨haB, _, x, hxX, hsc⟩ ↦ huniq_src x (hX hxX) a haB hsc ▸ hxX,
      fun haX ↦ ⟨hX haX, hB₁E (hX haX).1, a, haX, Equiv.Perm.SameCycle.refl ρ _⟩⟩
  have hinter₂ : (B₂ \ B₁) ∩ projGround E U_X = f '' X := by
    ext b; constructor
    · rintro ⟨hbB, hbE, x, hxX, hsc⟩
      refine ⟨x, hxX, ?_⟩
      rw [show f x = (huniq_pair x (hX hxX)).choose from dite_eq_left (hX hxX)]
      exact ((huniq_pair x (hX hxX)).choose_spec.2 b ⟨hbB, hbE, hsc⟩).symm
    · rintro ⟨x, hxX, rfl⟩
      obtain ⟨hfxB, hyE, hsc⟩ := hf_spec (hX hxX); exact ⟨hfxB, hyE, x, hxX, hsc⟩
  have hset_eq : (B₁ \ projGround E U_X) ∪ (B₂ ∩ projGround E U_X) = (B₁ \ X) ∪ f '' X := by
    rw [hpart_eq (projGround E U_X), hinter₁, hinter₂]
  rwa [hset_eq] at hbase_UX

/-- **Brualdi's theorem for gammoids**: every gammoid is strongly base-orderable. -/
theorem IsGammoid.isStronglyBaseOrderable {α : Type*} {M : Matroid α} (hM : IsGammoid M) :
    M.IsStronglyBaseOrderable := by
  obtain ⟨V, _, D, E, T, hIso⟩ := hM
  have htrans :
      (transversalMatroid (univ : Set V) (ingletonPiffFamily D T)).IsStronglyBaseOrderable :=
    isStronglyBaseOrderable_transversalMatroid Set.finite_univ (ingletonPiffFamily D T)
  have hstrict : (strictGammoid D T).IsStronglyBaseOrderable := by
    rw [strictGammoid_eq_dual_transversalMatroid]
    exact htrans.dual
  have hgam : (gammoid D E T).IsStronglyBaseOrderable := by
    have hEq : gammoid D E T = (strictGammoid D T) ＼ Eᶜ := by
      rw [gammoid_def, delete_eq_restrict, strictGammoid_ground, compl_eq_univ_sdiff,
        sdiff_sdiff_right_self, univ_inter]
    rw [hEq]
    exact hstrict.delete Eᶜ
  exact hIso.isStronglyBaseOrderable_iff.mpr hgam

end Brualdi

/-! ### 3. Non-Strong-Base-Orderability and Non-Gammoidity of $M(K_4)$ -/

section K4Counterexample

private lemma not_isStronglyBaseOrderable_cycleMatroidK4 :
    ¬ (Graph.ofSimpleGraph
        (SimpleGraph.completeGraph (Fin 4))).cycleMatroid.IsStronglyBaseOrderable := by
  rw [SimpleGraph.completeGraph_eq_top]
  exact not_isStronglyBaseOrderable_cycleMatroid_completeFour

/-- The graphic cycle matroid $M(K_4)$ is not a gammoid. -/
theorem not_isGammoid_cycleMatroidK4 :
    ¬ IsGammoid (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).cycleMatroid :=
  fun h ↦ not_isStronglyBaseOrderable_cycleMatroidK4 (IsGammoid.isStronglyBaseOrderable h)

/-- No minor of a gammoid is isomorphic to $M(K_4)$. -/
theorem IsGammoid.not_isIso_cycleMatroidK4_of_isMinor {α : Type*} {M M' : Matroid α}
    (hM : IsGammoid M) (hmin : M' ≤m M) :
    ¬ M'.IsIso (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).cycleMatroid :=
  fun hiso ↦ not_isStronglyBaseOrderable_cycleMatroidK4
    (hiso.isStronglyBaseOrderable_iff.mp ((IsGammoid.isStronglyBaseOrderable hM).minor hmin))

/-- No gammoid admits $M(K_4)$ as an isomorphic minor. -/
theorem IsGammoid.not_hasIsoMinor_cycleMatroidK4 {α : Type*} {M : Matroid α} (hM : IsGammoid M) :
    ¬ M.HasIsoMinor (Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))).cycleMatroid :=
  fun ⟨_, hmin, hiso⟩ ↦ IsGammoid.not_isIso_cycleMatroidK4_of_isMinor hM hmin hiso

end K4Counterexample

end PaperLib.Matroid
