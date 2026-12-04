module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.ArtinianIdealGluing.CechLifting
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.ArtinianIdealGluing.RegSeqGluing
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.ArtinianIdealGluing.TruncLocalization
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombNormalCech

/-!
# Flat Artinian Deformation Tower for the Aligned Rational Comb

Using the affine regular-sequence lifting and shifting machinery of `ArtinianIdealGluing`, the
first-order node-smoothing normal section of `CombNormalBundle`, and the Čech vanishing
`H¹(C, N_{C/ℙʳ}) = 0` of `CombNormalCech`, this module builds a complete compatible tower of flat
Artinian thickenings `(I₀ n, I₁ n)` of the aligned rational comb `C` over `k[ε] / (ε ^ (n + 1))`
for all `n : ℕ` (`exists_comb_flatDeformTower`), gluing across `chartGlueEquiv` on `U₀₁` and
realizing first-order node smoothing at every node.

## Main declarations

* `AlgebraicGeometry.exists_comb_flatDeformTower`: existence of a compatible flat Artinian
  deformation tower `(I₀ n, I₁ n)` over `k[ε] / (ε ^ (n + 1))` for all `n : ℕ`, gluing across
  `chartGlueEquiv` and smoothing every node at first order.
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace AlgebraicGeometry

section CombGlobalDeformation

variable {k : Type*} [Field k] {r s : ℕ}

private theorem prod_cover_eq_top {B : Type*} [CommRing B] {ι₁ ι₂ : Type*}
    (I : Ideal B) (s₁ : ι₁ → B) (s₂ : ι₂ → B)
    (h1 : I ⊔ Ideal.span (Set.range s₁) = ⊤) (h2 : I ⊔ Ideal.span (Set.range s₂) = ⊤) :
    I ⊔ Ideal.span (Set.range fun p : ι₁ × ι₂ ↦ s₁ p.1 * s₂ p.2) = ⊤ := by
  by_contra hne
  obtain ⟨P, hPmax, hle⟩ := Ideal.exists_le_maximal _ hne
  have hPprime := hPmax.isPrime
  have hI : I ≤ P := le_sup_left.trans hle
  have hprod : ∀ (u : ι₁) (v : ι₂), s₁ u * s₂ v ∈ P := fun u v ↦
    (le_sup_right.trans hle) (Ideal.subset_span ⟨(u, v), rfl⟩)
  by_cases hs1 : ∀ u : ι₁, s₁ u ∈ P
  · exact hPmax.ne_top (top_le_iff.mp (h1 ▸ sup_le hI
      (Ideal.span_le.mpr (by rintro _ ⟨u, rfl⟩; exact hs1 u))))
  · obtain ⟨u, hu⟩ := Classical.not_forall.mp hs1
    have hs2 : ∀ v : ι₂, s₂ v ∈ P := fun v ↦
      (hPprime.mem_or_mem (hprod u v)).resolve_left hu
    exact hPmax.ne_top (top_le_iff.mp (h2 ▸ sup_le hI
      (Ideal.span_le.mpr (by rintro _ ⟨v, rfl⟩; exact hs2 v))))

private theorem map_truncProj_map_truncMap {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (n : ℕ) (K : Ideal (TruncPoly R (n + 1))) :
    Ideal.map (truncProj S n) (Ideal.map (truncMap φ (n + 1)) K) =
      Ideal.map (truncMap φ n) (Ideal.map (truncProj R n) K) := by
  rw [Ideal.map_map, Ideal.map_map]
  congr 1; exact RingHom.ext fun x ↦ truncProj_truncMap φ n x

private theorem map_truncToBase_map_truncMap {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (n : ℕ) (K : Ideal (TruncPoly R n)) :
    Ideal.map (truncToBase S n) (Ideal.map (truncMap φ n) K) =
      Ideal.map φ (Ideal.map (truncToBase R n) K) := by
  rw [Ideal.map_map, Ideal.map_map]
  congr 1; exact RingHom.ext fun x ↦ truncToBase_truncMap φ n x

private theorem map_truncMap_map_truncC {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (n : ℕ) (K : Ideal R) :
    Ideal.map (truncMap φ n) (Ideal.map (truncC R n) K) =
      Ideal.map (truncC S n) (Ideal.map φ K) := by
  rw [Ideal.map_map, Ideal.map_map]
  congr 1; exact RingHom.ext fun x ↦ truncMap_truncC φ n x

/-- Given two lifts `L₀, L₁` over a ring `B` that are local regular-sequence lifts on a cover
`Away (w p)` of `Spec(B / IB)` and agree mod `ε^(n+1)`, glue the local `normalDiff` sections into
a unique global normal section `ξ : IB →ₗ[B] (B ⧸ IB)`. -/
private theorem exists_overlap_normalDiff {B : Type*} [CommRing B] {ι : Type*} [Finite ι]
    (IB : Ideal B) (w : ι → B) (hcov : IB ⊔ Ideal.span (Set.range w) = ⊤) {n : ℕ}
    (L₀ L₁ : Ideal (TruncPoly B (n + 1)))
    (hL₀_w : ∀ p : ι, IsRegSeqLift (Ideal.map (algebraMap B (Localization.Away (w p))) IB) (n + 1)
      (Ideal.map (truncMap (algebraMap B (Localization.Away (w p))) (n + 1)) L₀))
    (hL₁_w : ∀ p : ι, IsRegSeqLift (Ideal.map (algebraMap B (Localization.Away (w p))) IB) (n + 1)
      (Ideal.map (truncMap (algebraMap B (Localization.Away (w p))) (n + 1)) L₁))
    (hprev : Ideal.map (truncProj B n) L₀ = Ideal.map (truncProj B n) L₁) :
    ∃ ξ : IB →ₗ[B] (B ⧸ IB),
      (∀ (p : ι)
        (ha : Ideal.map (truncProj (Localization.Away (w p)) n)
            (Ideal.map (truncMap (algebraMap B (Localization.Away (w p))) (n + 1)) L₀) =
          Ideal.map (truncProj (Localization.Away (w p)) n)
            (Ideal.map (truncMap (algebraMap B (Localization.Away (w p))) (n + 1)) L₁)),
          restrictNormalAway IB (w p) ξ =
            normalDiff (hL₀_w p).isKoszulLift (hL₁_w p).isKoszulLift ha) ∧
      (L₀ = L₁ → ξ = 0) := by
  have hproj_comm_B : ∀ (t : B) (K : Ideal (TruncPoly B (n + 1))),
      Ideal.map (truncProj (Localization.Away t) n)
          (Ideal.map (truncMap (algebraMap B (Localization.Away t)) (n + 1)) K) =
        Ideal.map (truncMap (algebraMap B (Localization.Away t)) n)
          (Ideal.map (truncProj B n) K) := by
    intro t K
    rw [Ideal.map_map, Ideal.map_map]
    congr 1; exact RingHom.ext fun x ↦ truncProj_truncMap _ n x
  have hagree_w : ∀ p : ι,
      Ideal.map (truncProj (Localization.Away (w p)) n)
          (Ideal.map (truncMap (algebraMap B (Localization.Away (w p))) (n + 1)) L₀) =
        Ideal.map (truncProj (Localization.Away (w p)) n)
          (Ideal.map (truncMap (algebraMap B (Localization.Away (w p))) (n + 1)) L₁) :=
    fun p ↦ by rw [hproj_comm_B, hproj_comm_B, hprev]
  let ξ_loc : ∀ p : ι,
      Ideal.map (algebraMap B (Localization.Away (w p))) IB
        →ₗ[Localization.Away (w p)]
        (Localization.Away (w p) ⧸ Ideal.map (algebraMap B (Localization.Away (w p))) IB) :=
    fun p ↦ normalDiff (hL₀_w p).isKoszulLift (hL₁_w p).isKoszulLift (hagree_w p)
  have hξ_overlap : ∀ p q : ι,
      restrictNormalOfDvd IB (dvd_mul_right (w p) (w q)) (ξ_loc p) =
        restrictNormalOfDvd IB (dvd_mul_left (w q) (w p)) (ξ_loc q) := fun p q ↦ by
    have hmap_L : ∀ {t₁ t₂ : B} (hdvd : t₁ ∣ t₂) (K : Ideal (TruncPoly B (n + 1))),
        Ideal.map (truncMap (locAwayLiftOfDvd hdvd) (n + 1))
            (Ideal.map (truncMap (algebraMap B (Localization.Away t₁)) (n + 1)) K) =
          Ideal.map (truncMap (algebraMap B (Localization.Away t₂)) (n + 1)) K := by
      intro t₁ t₂ hdvd K
      rw [Ideal.map_map]
      congr 1
      exact RingHom.ext fun x ↦ by
        rw [RingHom.comp_apply, ← truncMap_comp]
        have h : (locAwayLiftOfDvd hdvd).comp (algebraMap B (Localization.Away t₁)) =
            algebraMap B (Localization.Away t₂) :=
          RingHom.ext fun b ↦ locAwayLiftOfDvd_algebraMap hdvd b
        rw [h]
    have hL₀_pq : IsRegSeqLift (Ideal.map (algebraMap B (Localization.Away (w p * w q))) IB)
        (n + 1) (Ideal.map (truncMap (algebraMap B (Localization.Away (w p * w q))) (n + 1)) L₀) :=
      by
        rw [← hmap_L (dvd_mul_right (w p) (w q))]
        exact (map_ideal_locAwayLiftOfDvd _ IB) ▸ (hL₀_w p).of_locAwayLiftOfDvd _
    have hL₁_pq : IsRegSeqLift (Ideal.map (algebraMap B (Localization.Away (w p * w q))) IB)
        (n + 1) (Ideal.map (truncMap (algebraMap B (Localization.Away (w p * w q))) (n + 1)) L₁) :=
      by
        rw [← hmap_L (dvd_mul_right (w p) (w q))]
        exact (map_ideal_locAwayLiftOfDvd _ IB) ▸ (hL₁_w p).of_locAwayLiftOfDvd _
    have ha_pq : Ideal.map (truncProj _ n)
          (Ideal.map (truncMap (algebraMap B (Localization.Away (w p * w q))) (n + 1)) L₀) =
        Ideal.map (truncProj _ n)
          (Ideal.map (truncMap (algebraMap B (Localization.Away (w p * w q))) (n + 1)) L₁) := by
      rw [hproj_comm_B, hproj_comm_B, hprev]
    have hp := normalDiff_locAwayLiftOfDvd IB (dvd_mul_right (w p) (w q))
      (hL₀_w p) (hL₁_w p) (hagree_w p)
      (by rw [hmap_L (dvd_mul_right (w p) (w q)) L₀]; exact hL₀_pq)
      (by rw [hmap_L (dvd_mul_right (w p) (w q)) L₁]; exact hL₁_pq)
      (by rw [hmap_L (dvd_mul_right (w p) (w q)) L₀, hmap_L (dvd_mul_right (w p) (w q)) L₁]
          exact ha_pq)
    have hq := normalDiff_locAwayLiftOfDvd IB (dvd_mul_left (w q) (w p))
      (hL₀_w q) (hL₁_w q) (hagree_w q)
      (by rw [hmap_L (dvd_mul_left (w q) (w p)) L₀]; exact hL₀_pq)
      (by rw [hmap_L (dvd_mul_left (w q) (w p)) L₁]; exact hL₁_pq)
      (by rw [hmap_L (dvd_mul_left (w q) (w p)) L₀, hmap_L (dvd_mul_left (w q) (w p)) L₁]
          exact ha_pq)
    rw [← hp, ← hq]
    exact normalDiff_congr
      ((hmap_L (dvd_mul_right (w p) (w q)) L₀).trans (hmap_L (dvd_mul_left (w q) (w p)) L₀).symm)
      ((hmap_L (dvd_mul_right (w p) (w q)) L₁).trans (hmap_L (dvd_mul_left (w q) (w p)) L₁).symm)
      _ _ _ _ _ _
  obtain ⟨ξ, hξ_loc, hξ_uniq⟩ := exists_unique_glue_normal IB w hcov ξ_loc hξ_overlap
  refine ⟨ξ, fun p ha ↦ hξ_loc p, fun hL_eq ↦ ?_⟩
  symm
  refine hξ_uniq 0 fun p ↦ ?_
  rw [restrictNormalAway_zero]
  symm
  change normalDiff (hL₀_w p).isKoszulLift (hL₁_w p).isKoszulLift (hagree_w p) = 0
  have hself : ∀ (K : Ideal (TruncPoly B (n + 1))) (hK : K = L₁)
      (h0 : IsKoszulLift (Ideal.map (algebraMap B (Localization.Away (w p))) IB) (n + 1)
        (Ideal.map (truncMap (algebraMap B (Localization.Away (w p))) (n + 1)) K))
      (h1 : IsKoszulLift (Ideal.map (algebraMap B (Localization.Away (w p))) IB) (n + 1)
        (Ideal.map (truncMap (algebraMap B (Localization.Away (w p))) (n + 1)) L₁))
      (ha : Ideal.map (truncProj _ n)
          (Ideal.map (truncMap (algebraMap B (Localization.Away (w p))) (n + 1)) K) =
        Ideal.map (truncProj _ n)
          (Ideal.map (truncMap (algebraMap B (Localization.Away (w p))) (n + 1)) L₁)),
      normalDiff h0 h1 ha = 0 := by
    intro K hK; subst hK; intro h0 h1 ha
    have hadd := normalDiff_add h0 h0 h0 rfl rfl
    exact add_left_cancel (hadd.trans (add_zero _).symm)
  exact hself L₀ hL_eq _ _ _

/-- Product cover element `w (u, v) = s₁(u) * eGlue(s₀(v))` on `U₀₁ = Spec (P_{Y₀})`. -/
private noncomputable def overlapElem (hr : 2 ≤ r) (C : RationalComb k r s)
    (p : CoverIdx r s × CoverIdx r s) :
    Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
      MvPolynomial (Fin r) k) :=
  let P := MvPolynomial (Fin r) k
  let hr1 : 1 ≤ r := Nat.le_of_succ_le hr
  algebraMap P (Localization.Away (MvPolynomial.X (chart1Zero hr1) : P)) (coverElem1 hr C p.1) *
    (chartGlueEquiv k hr1).toRingEquiv
      (algebraMap P (Localization.Away (MvPolynomial.X (chart0Last hr1) : P))
        (coverElem0 hr C p.2))

/-- Canonical localization map `P_{coverElem1 p.1} →+* (P_{Y₀})_{overlapElem p}`. -/
private noncomputable def overlapMap1 (hr : 2 ≤ r) (C : RationalComb k r s)
    (p : CoverIdx r s × CoverIdx r s) :
    Localization.Away (coverElem1 hr C p.1) →+* Localization.Away (overlapElem hr C p) :=
  let P := MvPolynomial (Fin r) k
  let hr1 : 1 ≤ r := Nat.le_of_succ_le hr
  let yZero : P := MvPolynomial.X (chart1Zero hr1)
  let B := Localization.Away yZero
  let sB : B := algebraMap P B (coverElem1 hr C p.1)
  let tB : B := (chartGlueEquiv k hr1).toRingEquiv
    (algebraMap P (Localization.Away (MvPolynomial.X (chart0Last hr1) : P)) (coverElem0 hr C p.2))
  (locAwayLiftOfDvd (show sB ∣ overlapElem hr C p from dvd_mul_right sB tB)).comp
    ((locAwayDvdEquiv (coverElem1 hr C p.1) rfl).symm.toRingHom.comp
      (locAwayLiftOfDvd (dvd_mul_left (coverElem1 hr C p.1) yZero)))

/-- Canonical localization map `P_{coverElem0 p.2} →+* (P_{Y₀})_{overlapElem p}`. -/
private noncomputable def overlapMap0 (hr : 2 ≤ r) (C : RationalComb k r s)
    (p : CoverIdx r s × CoverIdx r s) :
    Localization.Away (coverElem0 hr C p.2) →+* Localization.Away (overlapElem hr C p) :=
  let P := MvPolynomial (Fin r) k
  let hr1 : 1 ≤ r := Nat.le_of_succ_le hr
  let xLast : P := MvPolynomial.X (chart0Last hr1)
  let yZero : P := MvPolynomial.X (chart1Zero hr1)
  let eGlue := (chartGlueEquiv k hr1).toRingEquiv
  let A := Localization.Away xLast
  let B := Localization.Away yZero
  let sB : B := algebraMap P B (coverElem1 hr C p.1)
  let tB : B := eGlue (algebraMap P A (coverElem0 hr C p.2))
  (locAwayLiftOfDvd (show tB ∣ overlapElem hr C p from dvd_mul_left tB sB)).comp
    ((locAwayRingEquiv eGlue (algebraMap P A (coverElem0 hr C p.2))).toRingHom.comp
      ((locAwayDvdEquiv (coverElem0 hr C p.2) rfl).symm.toRingHom.comp
        (locAwayLiftOfDvd (dvd_mul_left (coverElem0 hr C p.2) xLast))))

private theorem overlapMap1_algebraMap (hr : 2 ≤ r) (C : RationalComb k r s)
    (p : CoverIdx r s × CoverIdx r s) (f : MvPolynomial (Fin r) k) :
    overlapMap1 hr C p (algebraMap _ _ f) =
      algebraMap (Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
        MvPolynomial (Fin r) k)) (Localization.Away (overlapElem hr C p))
        (algebraMap _ _ f) := by
  let P := MvPolynomial (Fin r) k
  let hr1 : 1 ≤ r := Nat.le_of_succ_le hr
  let yZero : P := MvPolynomial.X (chart1Zero hr1)
  let B := Localization.Away yZero
  let sB : B := algebraMap P B (coverElem1 hr C p.1)
  let tB : B := (chartGlueEquiv k hr1).toRingEquiv
    (algebraMap P (Localization.Away (MvPolynomial.X (chart0Last hr1) : P)) (coverElem0 hr C p.2))
  dsimp only [overlapMap1]
  rw [RingHom.comp_apply, RingHom.comp_apply, locAwayLiftOfDvd_algebraMap]
  have hsymm : (locAwayDvdEquiv (coverElem1 hr C p.1) rfl).symm
      (algebraMap P (Localization.Away (yZero * coverElem1 hr C p.1)) f) =
      algebraMap B (Localization.Away sB) (algebraMap P B f) := by
    apply (locAwayDvdEquiv (coverElem1 hr C p.1) rfl).injective
    rw [RingEquiv.apply_symm_apply, locAwayDvdEquiv_algebraMap, locAwayLiftOfDvd_algebraMap]
  change locAwayLiftOfDvd (show sB ∣ overlapElem hr C p from dvd_mul_right sB tB)
    ((locAwayDvdEquiv (coverElem1 hr C p.1) rfl).symm _) = _
  rw [hsymm, locAwayLiftOfDvd_algebraMap]

private theorem overlapMap0_algebraMap (hr : 2 ≤ r) (C : RationalComb k r s)
    (p : CoverIdx r s × CoverIdx r s) (f : MvPolynomial (Fin r) k) :
    overlapMap0 hr C p (algebraMap _ _ f) =
      algebraMap (Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
        MvPolynomial (Fin r) k)) (Localization.Away (overlapElem hr C p))
        ((chartGlueEquiv k (Nat.le_of_succ_le hr)).toRingEquiv (algebraMap _ _ f)) := by
  let P := MvPolynomial (Fin r) k
  let hr1 : 1 ≤ r := Nat.le_of_succ_le hr
  let xLast : P := MvPolynomial.X (chart0Last hr1)
  let yZero : P := MvPolynomial.X (chart1Zero hr1)
  let eGlue := (chartGlueEquiv k hr1).toRingEquiv
  let A := Localization.Away xLast
  let B := Localization.Away yZero
  let sB : B := algebraMap P B (coverElem1 hr C p.1)
  let tB : B := eGlue (algebraMap P A (coverElem0 hr C p.2))
  dsimp only [overlapMap0]
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, locAwayLiftOfDvd_algebraMap]
  have hsymm : (locAwayDvdEquiv (coverElem0 hr C p.2) rfl).symm
      (algebraMap P (Localization.Away (xLast * coverElem0 hr C p.2)) f) =
      algebraMap A (Localization.Away (algebraMap P A (coverElem0 hr C p.2)))
        (algebraMap P A f) := by
    apply (locAwayDvdEquiv (coverElem0 hr C p.2) rfl).injective
    rw [RingEquiv.apply_symm_apply, locAwayDvdEquiv_algebraMap, locAwayLiftOfDvd_algebraMap]
  change locAwayLiftOfDvd (show tB ∣ overlapElem hr C p from dvd_mul_left tB sB)
    (locAwayRingEquiv eGlue _ ((locAwayDvdEquiv (coverElem0 hr C p.2) rfl).symm _)) = _
  rw [hsymm, locAwayRingEquiv_algebraMap, locAwayLiftOfDvd_algebraMap]

private theorem normalDiff_map_eq {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    (φ : R₁ →+* R₂) {n : ℕ}
    {I₁ : Ideal R₁} {J₁ K₁ : Ideal (TruncPoly R₁ (n + 1))}
    (hJ₁ : IsKoszulLift I₁ (n + 1) J₁) (hK₁ : IsKoszulLift I₁ (n + 1) K₁)
    (ha₁ : Ideal.map (truncProj R₁ n) J₁ = Ideal.map (truncProj R₁ n) K₁)
    {I₂ : Ideal R₂} (hI : Ideal.map φ I₁ = I₂)
    {J₂ K₂ : Ideal (TruncPoly R₂ (n + 1))}
    (hJ : Ideal.map (truncMap φ (n + 1)) J₁ = J₂)
    (hK : Ideal.map (truncMap φ (n + 1)) K₁ = K₂)
    (hJ₂ : IsKoszulLift I₂ (n + 1) J₂) (hK₂ : IsKoszulLift I₂ (n + 1) K₂)
    (ha₂ : Ideal.map (truncProj R₂ n) J₂ = Ideal.map (truncProj R₂ n) K₂)
    (x : I₁) (y : I₂) (hxy : φ x.1 = y.1) :
    normalDiff hJ₂ hK₂ ha₂ y =
      Ideal.quotientMap I₂ φ (hI ▸ Ideal.le_comap_map) (normalDiff hJ₁ hK₁ ha₁ x) := by
  subst hI hJ hK
  have hy : y = ⟨φ x.1, Ideal.mem_map_of_mem φ x.2⟩ := Subtype.ext hxy.symm
  rw [hy]
  exact normalDiff_map φ hJ₁ hK₁ ha₁ hJ₂ hK₂ ha₂ x

private theorem overlapMap1_ideal (hr : 2 ≤ r) (C : RationalComb k r s)
    (p : CoverIdx r s × CoverIdx r s) :
    let P := MvPolynomial (Fin r) k
    let B := Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) : P)
    Ideal.map (overlapMap1 hr C p)
        (Ideal.map (algebraMap P (Localization.Away (coverElem1 hr C p.1))) (combIdeal1 C)) =
      Ideal.map (algebraMap B (Localization.Away (overlapElem hr C p)))
        (Ideal.map (algebraMap P B) (combIdeal1 C)) := by
  intro P B
  rw [Ideal.map_map, Ideal.map_map]
  congr 1; exact RingHom.ext fun f ↦ overlapMap1_algebraMap hr C p f

private theorem overlapMap0_ideal (hr : 2 ≤ r) (C : RationalComb k r s)
    (p : CoverIdx r s × CoverIdx r s) :
    let P := MvPolynomial (Fin r) k
    let B := Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) : P)
    Ideal.map (overlapMap0 hr C p)
        (Ideal.map (algebraMap P (Localization.Away (coverElem0 hr C p.2))) (combIdeal0 C)) =
      Ideal.map (algebraMap B (Localization.Away (overlapElem hr C p)))
        (Ideal.map (algebraMap P B) (combIdeal1 C)) := by
  intro P B
  rw [← map_combIdeal0_chartGlueEquiv (Nat.le_of_succ_le hr) C,
    Ideal.map_map, Ideal.map_map, Ideal.map_map]
  congr 1; exact RingHom.ext fun f ↦ overlapMap0_algebraMap hr C p f

private theorem overlapMap1_trunc (hr : 2 ≤ r) (C : RationalComb k r s) {n : ℕ}
    (p : CoverIdx r s × CoverIdx r s) (K₁ : Ideal (TruncPoly (MvPolynomial (Fin r) k) (n + 1))) :
    let P := MvPolynomial (Fin r) k
    let B := Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) : P)
    Ideal.map (truncMap (overlapMap1 hr C p) (n + 1))
        (Ideal.map (truncMap (algebraMap P (Localization.Away (coverElem1 hr C p.1))) (n + 1))
          K₁) =
      Ideal.map (truncMap (algebraMap B (Localization.Away (overlapElem hr C p))) (n + 1))
        (Ideal.map (truncMap (algebraMap P B) (n + 1)) K₁) := by
  intro P B
  rw [Ideal.map_map, Ideal.map_map]
  congr 1
  exact RingHom.ext fun x ↦ by
    rw [RingHom.comp_apply, RingHom.comp_apply, ← truncMap_comp, ← truncMap_comp]
    have h : (overlapMap1 hr C p).comp (algebraMap P (Localization.Away (coverElem1 hr C p.1))) =
        (algebraMap B (Localization.Away (overlapElem hr C p))).comp (algebraMap P B) :=
      RingHom.ext fun f ↦ overlapMap1_algebraMap hr C p f
    rw [h]

private theorem overlapMap0_trunc (hr : 2 ≤ r) (C : RationalComb k r s) {n : ℕ}
    (p : CoverIdx r s × CoverIdx r s) (K₀ : Ideal (TruncPoly (MvPolynomial (Fin r) k) (n + 1))) :
    let P := MvPolynomial (Fin r) k
    let hr1 : 1 ≤ r := Nat.le_of_succ_le hr
    let A := Localization.Away (MvPolynomial.X (chart0Last hr1) : P)
    let B := Localization.Away (MvPolynomial.X (chart1Zero hr1) : P)
    Ideal.map (truncMap (overlapMap0 hr C p) (n + 1))
        (Ideal.map (truncMap (algebraMap P (Localization.Away (coverElem0 hr C p.2))) (n + 1))
          K₀) =
      Ideal.map (truncMap (algebraMap B (Localization.Away (overlapElem hr C p))) (n + 1))
        (Ideal.map (truncMap (chartGlueEquiv k hr1).toRingEquiv.toRingHom (n + 1))
          (Ideal.map (truncMap (algebraMap P A) (n + 1)) K₀)) := by
  intro P hr1 A B
  rw [Ideal.map_map, Ideal.map_map, Ideal.map_map]
  congr 1
  exact RingHom.ext fun x ↦ by
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, ← truncMap_comp,
      ← truncMap_comp, ← truncMap_comp]
    have h : (overlapMap0 hr C p).comp (algebraMap P (Localization.Away (coverElem0 hr C p.2))) =
        ((algebraMap B (Localization.Away (overlapElem hr C p))).comp
          (chartGlueEquiv k hr1).toRingEquiv.toRingHom).comp (algebraMap P A) :=
      RingHom.ext fun f ↦ overlapMap0_algebraMap hr C p f
    rw [h]

private theorem overlapMap1_regSeq (hr : 2 ≤ r) (C : RationalComb k r s) {n : ℕ}
    (p : CoverIdx r s × CoverIdx r s) {K₁ : Ideal (TruncPoly (MvPolynomial (Fin r) k) (n + 1))}
    (hK₁ : IsRegSeqLift
      (Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (coverElem1 hr C p.1)))
        (combIdeal1 C)) (n + 1)
      (Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
        (Localization.Away (coverElem1 hr C p.1))) (n + 1)) K₁)) :
    let P := MvPolynomial (Fin r) k
    let B := Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) : P)
    IsRegSeqLift
      (Ideal.map (algebraMap B (Localization.Away (overlapElem hr C p)))
        (Ideal.map (algebraMap P B) (combIdeal1 C))) (n + 1)
      (Ideal.map (truncMap (algebraMap B (Localization.Away (overlapElem hr C p))) (n + 1))
        (Ideal.map (truncMap (algebraMap P B) (n + 1)) K₁)) := by
  intro P B
  let hr1 : 1 ≤ r := Nat.le_of_succ_le hr
  let yZero : P := MvPolynomial.X (chart1Zero hr1)
  let sB : B := algebraMap P B (coverElem1 hr C p.1)
  let tB : B := (chartGlueEquiv k hr1).toRingEquiv
    (algebraMap P (Localization.Away (MvPolynomial.X (chart0Last hr1) : P)) (coverElem0 hr C p.2))
  have hstep := ((hK₁.of_locAwayLiftOfDvd (dvd_mul_left (coverElem1 hr C p.1) yZero)).of_equiv
    (locAwayDvdEquiv (coverElem1 hr C p.1) rfl).symm).of_locAwayLiftOfDvd (dvd_mul_right sB tB)
  have hIb : Ideal.map (locAwayLiftOfDvd (dvd_mul_right sB tB))
      (Ideal.map (locAwayDvdEquiv (coverElem1 hr C p.1) rfl).symm.toRingHom
        (Ideal.map (locAwayLiftOfDvd (dvd_mul_left (coverElem1 hr C p.1) yZero))
          (Ideal.map (algebraMap P (Localization.Away (coverElem1 hr C p.1))) (combIdeal1 C)))) =
      Ideal.map (algebraMap B (Localization.Away (overlapElem hr C p)))
        (Ideal.map (algebraMap P B) (combIdeal1 C)) := by
    rw [← overlapMap1_ideal hr C p, Ideal.map_map, Ideal.map_map]; rfl
  have htr : Ideal.map (truncMap (locAwayLiftOfDvd (dvd_mul_right sB tB)) (n + 1))
      (Ideal.map (truncMap (locAwayDvdEquiv (coverElem1 hr C p.1) rfl).symm.toRingHom (n + 1))
        (Ideal.map (truncMap (locAwayLiftOfDvd (dvd_mul_left (coverElem1 hr C p.1) yZero)) (n + 1))
          (Ideal.map (truncMap (algebraMap P (Localization.Away (coverElem1 hr C p.1))) (n + 1))
            K₁))) =
      Ideal.map (truncMap (algebraMap B (Localization.Away (overlapElem hr C p))) (n + 1))
        (Ideal.map (truncMap (algebraMap P B) (n + 1)) K₁) := by
    rw [← overlapMap1_trunc hr C p K₁, Ideal.map_map, Ideal.map_map]
    congr 1
    exact RingHom.ext fun x ↦ by simp only [RingHom.comp_apply, ← truncMap_comp]; rfl
  rw [hIb, htr] at hstep
  exact hstep

private theorem overlapMap0_regSeq (hr : 2 ≤ r) (C : RationalComb k r s) {n : ℕ}
    (p : CoverIdx r s × CoverIdx r s) {K₀ : Ideal (TruncPoly (MvPolynomial (Fin r) k) (n + 1))}
    (hK₀ : IsRegSeqLift
      (Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (coverElem0 hr C p.2)))
        (combIdeal0 C)) (n + 1)
      (Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
        (Localization.Away (coverElem0 hr C p.2))) (n + 1)) K₀)) :
    let P := MvPolynomial (Fin r) k
    let hr1 : 1 ≤ r := Nat.le_of_succ_le hr
    let A := Localization.Away (MvPolynomial.X (chart0Last hr1) : P)
    let B := Localization.Away (MvPolynomial.X (chart1Zero hr1) : P)
    IsRegSeqLift
      (Ideal.map (algebraMap B (Localization.Away (overlapElem hr C p)))
        (Ideal.map (algebraMap P B) (combIdeal1 C))) (n + 1)
      (Ideal.map (truncMap (algebraMap B (Localization.Away (overlapElem hr C p))) (n + 1))
        (Ideal.map (truncMap (chartGlueEquiv k hr1).toRingEquiv.toRingHom (n + 1))
          (Ideal.map (truncMap (algebraMap P A) (n + 1)) K₀))) := by
  intro P hr1 A B
  let xLast : P := MvPolynomial.X (chart0Last hr1)
  let eGlue := (chartGlueEquiv k hr1).toRingEquiv
  let sB : B := algebraMap P B (coverElem1 hr C p.1)
  let tB : B := eGlue (algebraMap P A (coverElem0 hr C p.2))
  have hstep := (((hK₀.of_locAwayLiftOfDvd (dvd_mul_left (coverElem0 hr C p.2) xLast)).of_equiv
    (locAwayDvdEquiv (coverElem0 hr C p.2) rfl).symm).of_equiv
    (locAwayRingEquiv eGlue (algebraMap P A (coverElem0 hr C p.2)))).of_locAwayLiftOfDvd
    (dvd_mul_left tB sB)
  have hIb : Ideal.map (locAwayLiftOfDvd (dvd_mul_left tB sB))
      (Ideal.map (locAwayRingEquiv eGlue (algebraMap P A (coverElem0 hr C p.2))).toRingHom
        (Ideal.map (locAwayDvdEquiv (coverElem0 hr C p.2) rfl).symm.toRingHom
          (Ideal.map (locAwayLiftOfDvd (dvd_mul_left (coverElem0 hr C p.2) xLast))
            (Ideal.map (algebraMap P (Localization.Away (coverElem0 hr C p.2)))
              (combIdeal0 C))))) =
      Ideal.map (algebraMap B (Localization.Away (overlapElem hr C p)))
        (Ideal.map (algebraMap P B) (combIdeal1 C)) := by
    rw [← overlapMap0_ideal hr C p, Ideal.map_map, Ideal.map_map, Ideal.map_map]; rfl
  have htr : Ideal.map (truncMap (locAwayLiftOfDvd (dvd_mul_left tB sB)) (n + 1))
      (Ideal.map (truncMap (locAwayRingEquiv eGlue (algebraMap P A (coverElem0 hr C p.2))).toRingHom
          (n + 1))
        (Ideal.map (truncMap (locAwayDvdEquiv (coverElem0 hr C p.2) rfl).symm.toRingHom (n + 1))
          (Ideal.map (truncMap (locAwayLiftOfDvd (dvd_mul_left (coverElem0 hr C p.2) xLast))
              (n + 1))
            (Ideal.map (truncMap (algebraMap P (Localization.Away (coverElem0 hr C p.2))) (n + 1))
              K₀)))) =
      Ideal.map (truncMap (algebraMap B (Localization.Away (overlapElem hr C p))) (n + 1))
        (Ideal.map (truncMap eGlue.toRingHom (n + 1))
          (Ideal.map (truncMap (algebraMap P A) (n + 1)) K₀)) := by
    rw [← overlapMap0_trunc hr C p K₀, Ideal.map_map, Ideal.map_map, Ideal.map_map]
    congr 1
    exact RingHom.ext fun x ↦ by simp only [RingHom.comp_apply, ← truncMap_comp]; rfl
  rw [hIb, htr] at hstep
  exact hstep

private theorem overlap_normalDiff_chart0 (hr : 2 ≤ r) (C : RationalComb k r s) {n : ℕ}
    (p : CoverIdx r s × CoverIdx r s)
    (J₀ I₀' : Ideal (TruncPoly (MvPolynomial (Fin r) k) (n + 1)))
    (hJ₀_reg : IsRegSeqLift
      (Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (coverElem0 hr C p.2)))
        (combIdeal0 C)) (n + 1)
      (Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
        (Localization.Away (coverElem0 hr C p.2))) (n + 1)) J₀))
    (hI₀'_reg : IsRegSeqLift
      (Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (coverElem0 hr C p.2)))
        (combIdeal0 C)) (n + 1)
      (Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
        (Localization.Away (coverElem0 hr C p.2))) (n + 1)) I₀'))
    (hI₀'_proj : Ideal.map (truncProj (MvPolynomial (Fin r) k) n) J₀ =
      Ideal.map (truncProj (MvPolynomial (Fin r) k) n) I₀')
    (ν₀ : combIdeal0 C →ₗ[MvPolynomial (Fin r) k] (MvPolynomial (Fin r) k ⧸ combIdeal0 C))
    (hnd_v : ∀ ha, normalDiff hJ₀_reg.isKoszulLift hI₀'_reg.isKoszulLift ha =
      restrictNormalAway (combIdeal0 C) (coverElem0 hr C p.2) ν₀)
    (ha0 :
      let P := MvPolynomial (Fin r) k
      let hr1 : 1 ≤ r := Nat.le_of_succ_le hr
      let A := Localization.Away (MvPolynomial.X (chart0Last hr1) : P)
      let B := Localization.Away (MvPolynomial.X (chart1Zero hr1) : P)
      Ideal.map (truncProj (Localization.Away (overlapElem hr C p)) n)
          (Ideal.map (truncMap (algebraMap B (Localization.Away (overlapElem hr C p))) (n + 1))
            (Ideal.map (truncMap (chartGlueEquiv k hr1).toRingEquiv.toRingHom (n + 1))
              (Ideal.map (truncMap (algebraMap P A) (n + 1)) J₀))) =
        Ideal.map (truncProj (Localization.Away (overlapElem hr C p)) n)
          (Ideal.map (truncMap (algebraMap B (Localization.Away (overlapElem hr C p))) (n + 1))
            (Ideal.map (truncMap (chartGlueEquiv k hr1).toRingEquiv.toRingHom (n + 1))
              (Ideal.map (truncMap (algebraMap P A) (n + 1)) I₀')))) :
    let P := MvPolynomial (Fin r) k
    let hr1 : 1 ≤ r := Nat.le_of_succ_le hr
    let xLast : P := MvPolynomial.X (chart0Last hr1)
    let B := Localization.Away (MvPolynomial.X (chart1Zero hr1) : P)
    let IB : Ideal B := Ideal.map (algebraMap P B) (combIdeal1 C)
    normalDiff (overlapMap0_regSeq hr C p hJ₀_reg).isKoszulLift
        (overlapMap0_regSeq hr C p hI₀'_reg).isKoszulLift ha0 =
      restrictNormalAway IB (overlapElem hr C p)
        (transportNormal (chartGlueEquiv k hr1).toRingEquiv (map_combIdeal0_chartGlueEquiv hr1 C)
          (restrictNormalAway (combIdeal0 C) xLast ν₀)) := by
  intro P hr1 xLast B IB
  let eGlue := (chartGlueEquiv k hr1).toRingEquiv
  let A := Localization.Away xLast
  let IA : Ideal A := Ideal.map (algebraMap P A) (combIdeal0 C)
  have heGlue_I : Ideal.map eGlue.toRingHom IA = IB := map_combIdeal0_chartGlueEquiv hr1 C
  have hproj_v : Ideal.map (truncProj _ n)
        (Ideal.map (truncMap (algebraMap P (Localization.Away (coverElem0 hr C p.2))) (n + 1)) J₀) =
      Ideal.map (truncProj _ n)
        (Ideal.map (truncMap (algebraMap P (Localization.Away (coverElem0 hr C p.2))) (n + 1))
          I₀') := by
    rw [Ideal.map_map, Ideal.map_map]
    have hcomm : (truncProj _ n).comp
          (truncMap (algebraMap P (Localization.Away (coverElem0 hr C p.2))) (n + 1)) =
        (truncMap (algebraMap P (Localization.Away (coverElem0 hr C p.2))) n).comp
          (truncProj P n) := RingHom.ext fun x ↦ truncProj_truncMap _ n x
    rw [hcomm, ← Ideal.map_map, ← Ideal.map_map, hI₀'_proj]
  have hmem_IB : ∀ {f : P}, f ∈ combIdeal0 C → eGlue (algebraMap P A f) ∈ IB := by
    intro f hf
    rw [← heGlue_I]
    exact Ideal.mem_map_of_mem eGlue.toRingHom (Ideal.mem_map_of_mem _ hf)
  have htr0 : ∀ (f : combIdeal0 C),
      normalDiff (overlapMap0_regSeq hr C p hJ₀_reg).isKoszulLift
          (overlapMap0_regSeq hr C p hI₀'_reg).isKoszulLift ha0
        ⟨algebraMap B (Localization.Away (overlapElem hr C p)) (eGlue (algebraMap P A f.1)),
          Ideal.mem_map_of_mem _ (hmem_IB f.2)⟩ =
        restrictNormalAway IB (overlapElem hr C p)
          (transportNormal eGlue heGlue_I (restrictNormalAway (combIdeal0 C) xLast ν₀))
          ⟨algebraMap B (Localization.Away (overlapElem hr C p)) (eGlue (algebraMap P A f.1)),
            Ideal.mem_map_of_mem _ (hmem_IB f.2)⟩ := by
    intro f
    have h1 := normalDiff_map_eq (overlapMap0 hr C p) hJ₀_reg.isKoszulLift hI₀'_reg.isKoszulLift
      hproj_v (overlapMap0_ideal hr C p) (overlapMap0_trunc hr C p J₀)
      (overlapMap0_trunc hr C p I₀') (overlapMap0_regSeq hr C p hJ₀_reg).isKoszulLift
      (overlapMap0_regSeq hr C p hI₀'_reg).isKoszulLift ha0
      ⟨algebraMap P _ f.1, Ideal.mem_map_of_mem _ f.2⟩
      ⟨algebraMap B (Localization.Away (overlapElem hr C p)) (eGlue (algebraMap P A f.1)),
        Ideal.mem_map_of_mem _ (hmem_IB f.2)⟩
      (overlapMap0_algebraMap hr C p f.1)
    rw [hnd_v hproj_v, restrictNormalAway_apply] at h1
    let y0 : IB := ⟨eGlue (algebraMap P A f.1), hmem_IB f.2⟩
    rw [h1, restrictNormalAway_apply IB (overlapElem hr C p) _ y0]
    have htr_apply := transportNormal_apply eGlue heGlue_I
      (restrictNormalAway (combIdeal0 C) xLast ν₀)
      ⟨algebraMap P A f.1, Ideal.mem_map_of_mem _ f.2⟩
    change _ = quotMapAway IB (overlapElem hr C p)
      (transportNormal eGlue heGlue_I (restrictNormalAway (combIdeal0 C) xLast ν₀)
        ⟨eGlue (algebraMap P A f.1), _⟩)
    rw [htr_apply, restrictNormalAway_apply]
    obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (ν₀ f)
    rw [← hd, quotMapAway_mk, quotMapAway_mk, Ideal.quotientMap_mk, Ideal.quotientMap_mk,
      quotMapAway_mk]
    congr 1
    exact overlapMap0_algebraMap hr C p d
  apply normalAway_ext IB (overlapElem hr C p)
  intro y
  have hy_map : y.1 ∈ Ideal.map eGlue.toRingHom IA := by rw [heGlue_I]; exact y.2
  obtain ⟨z, hz, hzy⟩ :=
    (Ideal.mem_map_iff_of_surjective eGlue.toRingHom eGlue.surjective).mp hy_map
  have hzy' : eGlue z = y.1 := hzy
  obtain ⟨⟨⟨f, hf⟩, ⟨_, m, rfl⟩⟩, hmul⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers xLast) A).mp hz
  have hz_eq : z = (IsLocalization.Away.invSelf xLast : A) ^ m * algebraMap P A f := by
    have hcancel : (IsLocalization.Away.invSelf xLast : A) ^ m *
        algebraMap P A xLast ^ m = 1 := by
      rw [← mul_pow, mul_comm, IsLocalization.Away.mul_invSelf, one_pow]
    have hmul' : z * algebraMap P A xLast ^ m = algebraMap P A f := by
      simpa [map_pow] using hmul
    calc z = z * ((IsLocalization.Away.invSelf xLast : A) ^ m *
            algebraMap P A xLast ^ m) := by rw [hcancel, mul_one]
      _ = (IsLocalization.Away.invSelf xLast : A) ^ m * (z * algebraMap P A xLast ^ m) := by ring
      _ = (IsLocalization.Away.invSelf xLast : A) ^ m * algebraMap P A f := by rw [hmul']
  have hy_eq : (⟨algebraMap B (Localization.Away (overlapElem hr C p)) y.1,
        Ideal.mem_map_of_mem _ y.2⟩ :
        Ideal.map (algebraMap B (Localization.Away (overlapElem hr C p))) IB) =
      algebraMap B (Localization.Away (overlapElem hr C p))
          (eGlue ((IsLocalization.Away.invSelf xLast : A) ^ m)) •
        ⟨algebraMap B (Localization.Away (overlapElem hr C p)) (eGlue (algebraMap P A f)),
          Ideal.mem_map_of_mem _ (hmem_IB hf)⟩ := by
    apply Subtype.ext
    rw [Submodule.coe_smul, smul_eq_mul]
    dsimp only
    rw [← hzy', hz_eq, map_mul, map_mul]
  rw [hy_eq, LinearMap.map_smul, LinearMap.map_smul, htr0 ⟨f, hf⟩]

private theorem overlap_normalDiff_chart1 (hr : 2 ≤ r) (C : RationalComb k r s) {n : ℕ}
    (p : CoverIdx r s × CoverIdx r s)
    (J₁ I₁' : Ideal (TruncPoly (MvPolynomial (Fin r) k) (n + 1)))
    (hJ₁_reg : IsRegSeqLift
      (Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (coverElem1 hr C p.1)))
        (combIdeal1 C)) (n + 1)
      (Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
        (Localization.Away (coverElem1 hr C p.1))) (n + 1)) J₁))
    (hI₁'_reg : IsRegSeqLift
      (Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (coverElem1 hr C p.1)))
        (combIdeal1 C)) (n + 1)
      (Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
        (Localization.Away (coverElem1 hr C p.1))) (n + 1)) I₁'))
    (hI₁'_proj : Ideal.map (truncProj (MvPolynomial (Fin r) k) n) J₁ =
      Ideal.map (truncProj (MvPolynomial (Fin r) k) n) I₁')
    (ν₁ : combIdeal1 C →ₗ[MvPolynomial (Fin r) k] (MvPolynomial (Fin r) k ⧸ combIdeal1 C))
    (hnd_u : ∀ ha, normalDiff hJ₁_reg.isKoszulLift hI₁'_reg.isKoszulLift ha =
      restrictNormalAway (combIdeal1 C) (coverElem1 hr C p.1) ν₁)
    (ha1 :
      let P := MvPolynomial (Fin r) k
      let B := Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) : P)
      Ideal.map (truncProj (Localization.Away (overlapElem hr C p)) n)
          (Ideal.map (truncMap (algebraMap B (Localization.Away (overlapElem hr C p))) (n + 1))
            (Ideal.map (truncMap (algebraMap P B) (n + 1)) J₁)) =
        Ideal.map (truncProj (Localization.Away (overlapElem hr C p)) n)
          (Ideal.map (truncMap (algebraMap B (Localization.Away (overlapElem hr C p))) (n + 1))
            (Ideal.map (truncMap (algebraMap P B) (n + 1)) I₁'))) :
    let P := MvPolynomial (Fin r) k
    let yZero : P := MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr))
    let B := Localization.Away yZero
    let IB : Ideal B := Ideal.map (algebraMap P B) (combIdeal1 C)
    normalDiff (overlapMap1_regSeq hr C p hJ₁_reg).isKoszulLift
        (overlapMap1_regSeq hr C p hI₁'_reg).isKoszulLift ha1 =
      restrictNormalAway IB (overlapElem hr C p)
        (restrictNormalAway (combIdeal1 C) yZero ν₁) := by
  intro P yZero B IB
  have hproj_u : Ideal.map (truncProj _ n)
        (Ideal.map (truncMap (algebraMap P (Localization.Away (coverElem1 hr C p.1))) (n + 1)) J₁) =
      Ideal.map (truncProj _ n)
        (Ideal.map (truncMap (algebraMap P (Localization.Away (coverElem1 hr C p.1))) (n + 1))
          I₁') := by
    rw [Ideal.map_map, Ideal.map_map]
    have hcomm : (truncProj _ n).comp
          (truncMap (algebraMap P (Localization.Away (coverElem1 hr C p.1))) (n + 1)) =
        (truncMap (algebraMap P (Localization.Away (coverElem1 hr C p.1))) n).comp
          (truncProj P n) := RingHom.ext fun x ↦ truncProj_truncMap _ n x
    rw [hcomm, ← Ideal.map_map, ← Ideal.map_map, hI₁'_proj]
  have htr1 : ∀ (f : combIdeal1 C),
      normalDiff (overlapMap1_regSeq hr C p hJ₁_reg).isKoszulLift
          (overlapMap1_regSeq hr C p hI₁'_reg).isKoszulLift ha1
        ⟨algebraMap B (Localization.Away (overlapElem hr C p)) (algebraMap P B f.1),
          Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ f.2)⟩ =
        restrictNormalAway IB (overlapElem hr C p) (restrictNormalAway (combIdeal1 C) yZero ν₁)
          ⟨algebraMap B (Localization.Away (overlapElem hr C p)) (algebraMap P B f.1),
            Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ f.2)⟩ := by
    intro f
    have h1 := normalDiff_map_eq (overlapMap1 hr C p) hJ₁_reg.isKoszulLift hI₁'_reg.isKoszulLift
      hproj_u (overlapMap1_ideal hr C p) (overlapMap1_trunc hr C p J₁)
      (overlapMap1_trunc hr C p I₁') (overlapMap1_regSeq hr C p hJ₁_reg).isKoszulLift
      (overlapMap1_regSeq hr C p hI₁'_reg).isKoszulLift ha1
      ⟨algebraMap P _ f.1, Ideal.mem_map_of_mem _ f.2⟩
      ⟨algebraMap B (Localization.Away (overlapElem hr C p)) (algebraMap P B f.1),
        Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ f.2)⟩
      (overlapMap1_algebraMap hr C p f.1)
    rw [hnd_u hproj_u, restrictNormalAway_apply] at h1
    let y1 : IB := ⟨algebraMap P B f.1, Ideal.mem_map_of_mem _ f.2⟩
    rw [h1, restrictNormalAway_apply IB (overlapElem hr C p) _ y1, restrictNormalAway_apply]
    obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective (ν₁ f)
    rw [← hd, quotMapAway_mk, quotMapAway_mk, Ideal.quotientMap_mk, quotMapAway_mk]
    congr 1
    exact overlapMap1_algebraMap hr C p d
  apply normalAway_ext IB (overlapElem hr C p)
  intro y
  obtain ⟨⟨⟨f, hf⟩, ⟨_, m, rfl⟩⟩, hmul⟩ :=
    (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers yZero) B).mp y.2
  have hy_eq : (⟨algebraMap B (Localization.Away (overlapElem hr C p)) y.1,
        Ideal.mem_map_of_mem _ y.2⟩ :
        Ideal.map (algebraMap B (Localization.Away (overlapElem hr C p))) IB) =
      algebraMap B (Localization.Away (overlapElem hr C p))
          ((IsLocalization.Away.invSelf yZero : B) ^ m) •
        ⟨algebraMap B (Localization.Away (overlapElem hr C p)) (algebraMap P B f),
          Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hf)⟩ := by
    apply Subtype.ext
    rw [Submodule.coe_smul, smul_eq_mul]
    dsimp only
    rw [← map_mul]
    congr 1
    have hcancel : (IsLocalization.Away.invSelf yZero : B) ^ m *
        algebraMap P B yZero ^ m = 1 := by
      rw [← mul_pow, mul_comm, IsLocalization.Away.mul_invSelf, one_pow]
    have hmul' : y.1 * algebraMap P B yZero ^ m = algebraMap P B f := by
      simpa [map_pow] using hmul
    calc y.1 = y.1 * ((IsLocalization.Away.invSelf yZero : B) ^ m *
            algebraMap P B yZero ^ m) := by rw [hcancel, mul_one]
      _ = (IsLocalization.Away.invSelf yZero : B) ^ m * (y.1 * algebraMap P B yZero ^ m) := by ring
      _ = (IsLocalization.Away.invSelf yZero : B) ^ m * algebraMap P B f := by rw [hmul']
  rw [hy_eq, LinearMap.map_smul, LinearMap.map_smul, htr1 ⟨f, hf⟩]

private theorem comb_overlap_sup_eq_top [IsAlgClosed k] (hr : 2 ≤ r) (C : RationalComb k r s) :
    let P := MvPolynomial (Fin r) k
    let B := Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) : P)
    Ideal.map (algebraMap P B) (combIdeal1 C) ⊔
      Ideal.span (Set.range (overlapElem hr C)) = ⊤ := by
  intro P B
  have hr1 : 1 ≤ r := Nat.le_of_succ_le hr
  let A := Localization.Away (MvPolynomial.X (chart0Last hr1) : P)
  let eGlue := (chartGlueEquiv k hr1).toRingEquiv
  let IB : Ideal B := Ideal.map (algebraMap P B) (combIdeal1 C)
  let sB : CoverIdx r s → B := fun u ↦ algebraMap P B (coverElem1 hr C u)
  let tB : CoverIdx r s → B := fun v ↦ eGlue (algebraMap P A (coverElem0 hr C v))
  have hcov_sB : IB ⊔ Ideal.span (Set.range sB) = ⊤ := by
    have h1 := congrArg (Ideal.map (algebraMap P B)) (combIdeal1_sup_cover_eq_top hr C)
    rw [Ideal.map_sup, Ideal.map_span, ← Set.range_comp, Ideal.map_top] at h1
    exact h1
  have hcov_tB : IB ⊔ Ideal.span (Set.range tB) = ⊤ := by
    have h0 := congrArg (Ideal.map (algebraMap P A)) (combIdeal0_sup_cover_eq_top hr C)
    rw [Ideal.map_sup, Ideal.map_span, ← Set.range_comp, Ideal.map_top] at h0
    have h1 := congrArg (Ideal.map eGlue.toRingHom) h0
    rw [Ideal.map_sup, Ideal.map_span, ← Set.range_comp, Ideal.map_top,
      map_combIdeal0_chartGlueEquiv hr1 C] at h1
    exact h1
  exact prod_cover_eq_top IB sB tB hcov_sB hcov_tB

private theorem comb_shifted_overlap_eq [IsAlgClosed k] (hr : 2 ≤ r) (C : RationalComb k r s)
    {n : ℕ}
    (J₀ J₁ I₀' I₁' : Ideal (TruncPoly (MvPolynomial (Fin r) k) (n + 1)))
    (hJ₀_reg : ∀ u : CoverIdx r s,
      IsRegSeqLift
        (Ideal.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (coverElem0 hr C u))) (combIdeal0 C)) (n + 1)
        (Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (coverElem0 hr C u))) (n + 1)) J₀))
    (hJ₁_reg : ∀ u : CoverIdx r s,
      IsRegSeqLift
        (Ideal.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (coverElem1 hr C u))) (combIdeal1 C)) (n + 1)
        (Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (coverElem1 hr C u))) (n + 1)) J₁))
    (hI₀'_proj : Ideal.map (truncProj (MvPolynomial (Fin r) k) n) J₀ =
      Ideal.map (truncProj (MvPolynomial (Fin r) k) n) I₀')
    (hI₁'_proj : Ideal.map (truncProj (MvPolynomial (Fin r) k) n) J₁ =
      Ideal.map (truncProj (MvPolynomial (Fin r) k) n) I₁')
    (hI₀'_base : Ideal.map (truncToBase (MvPolynomial (Fin r) k) (n + 1)) I₀' = combIdeal0 C)
    (hI₁'_base : Ideal.map (truncToBase (MvPolynomial (Fin r) k) (n + 1)) I₁' = combIdeal1 C)
    (hI₀'_reg : ∀ u : CoverIdx r s,
      IsRegSeqLift
        (Ideal.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (coverElem0 hr C u))) (combIdeal0 C)) (n + 1)
        (Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (coverElem0 hr C u))) (n + 1)) I₀'))
    (hI₁'_reg : ∀ u : CoverIdx r s,
      IsRegSeqLift
        (Ideal.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (coverElem1 hr C u))) (combIdeal1 C)) (n + 1)
        (Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (coverElem1 hr C u))) (n + 1)) I₁'))
    (hglue_prev' :
      let P := MvPolynomial (Fin r) k
      let hr1 : 1 ≤ r := Nat.le_of_succ_le hr
      let A := Localization.Away (MvPolynomial.X (chart0Last hr1) : P)
      let B := Localization.Away (MvPolynomial.X (chart1Zero hr1) : P)
      Ideal.map (truncProj B n)
          (Ideal.map (truncMap (chartGlueEquiv k hr1).toRingEquiv.toRingHom (n + 1))
            (Ideal.map (truncMap (algebraMap P A) (n + 1)) J₀)) =
        Ideal.map (truncProj B n)
          (Ideal.map (truncMap (algebraMap P B) (n + 1)) J₁))
    (ξ :
      let P := MvPolynomial (Fin r) k
      let B := Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) : P)
      Ideal.map (algebraMap P B) (combIdeal1 C) →ₗ[B]
        (B ⧸ Ideal.map (algebraMap P B) (combIdeal1 C)))
    (hξ_loc : ∀ (p : CoverIdx r s × CoverIdx r s)
      (ha :
        let P := MvPolynomial (Fin r) k
        let hr1 : 1 ≤ r := Nat.le_of_succ_le hr
        let A := Localization.Away (MvPolynomial.X (chart0Last hr1) : P)
        let B := Localization.Away (MvPolynomial.X (chart1Zero hr1) : P)
        Ideal.map (truncProj (Localization.Away (overlapElem hr C p)) n)
          (Ideal.map (truncMap (algebraMap B (Localization.Away (overlapElem hr C p))) (n + 1))
            (Ideal.map (truncMap (chartGlueEquiv k hr1).toRingEquiv.toRingHom (n + 1))
              (Ideal.map (truncMap (algebraMap P A) (n + 1)) J₀))) =
        Ideal.map (truncProj (Localization.Away (overlapElem hr C p)) n)
          (Ideal.map (truncMap (algebraMap B (Localization.Away (overlapElem hr C p))) (n + 1))
            (Ideal.map (truncMap (algebraMap P B) (n + 1)) J₁))),
      restrictNormalAway
        (Ideal.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
            MvPolynomial (Fin r) k))) (combIdeal1 C))
        (overlapElem hr C p) ξ =
        normalDiff (overlapMap0_regSeq hr C p (hJ₀_reg p.2)).isKoszulLift
          (overlapMap1_regSeq hr C p (hJ₁_reg p.1)).isKoszulLift ha)
    (ν₀ : combIdeal0 C →ₗ[MvPolynomial (Fin r) k] (MvPolynomial (Fin r) k ⧸ combIdeal0 C))
    (ν₁ : combIdeal1 C →ₗ[MvPolynomial (Fin r) k] (MvPolynomial (Fin r) k ⧸ combIdeal1 C))
    (hI₀'_nd : ∀ (u : CoverIdx r s)
      (ha : Ideal.map (truncProj (Localization.Away (coverElem0 hr C u)) n)
          (Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
            (Localization.Away (coverElem0 hr C u))) (n + 1)) J₀) =
        Ideal.map (truncProj (Localization.Away (coverElem0 hr C u)) n)
          (Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
            (Localization.Away (coverElem0 hr C u))) (n + 1)) I₀')),
      normalDiff (hJ₀_reg u).isKoszulLift (hI₀'_reg u).isKoszulLift ha =
        restrictNormalAway (combIdeal0 C) (coverElem0 hr C u) ν₀)
    (hI₁'_nd : ∀ (u : CoverIdx r s)
      (ha : Ideal.map (truncProj (Localization.Away (coverElem1 hr C u)) n)
          (Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
            (Localization.Away (coverElem1 hr C u))) (n + 1)) J₁) =
        Ideal.map (truncProj (Localization.Away (coverElem1 hr C u)) n)
          (Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
            (Localization.Away (coverElem1 hr C u))) (n + 1)) I₁')),
      normalDiff (hJ₁_reg u).isKoszulLift (hI₁'_reg u).isKoszulLift ha =
        restrictNormalAway (combIdeal1 C) (coverElem1 hr C u) ν₁)
    (hsplit :
      let P := MvPolynomial (Fin r) k
      let hr1 : 1 ≤ r := Nat.le_of_succ_le hr
      let xLast : P := MvPolynomial.X (chart0Last hr1)
      let yZero : P := MvPolynomial.X (chart1Zero hr1)
      transportNormal (chartGlueEquiv k hr1).toRingEquiv (map_combIdeal0_chartGlueEquiv hr1 C)
          (restrictNormalAway (combIdeal0 C) xLast ν₀) -
        restrictNormalAway (combIdeal1 C) yZero ν₁ = ξ) :
    let P := MvPolynomial (Fin r) k
    let hr1 : 1 ≤ r := Nat.le_of_succ_le hr
    let A := Localization.Away (MvPolynomial.X (chart0Last hr1) : P)
    let B := Localization.Away (MvPolynomial.X (chart1Zero hr1) : P)
    Ideal.map (truncMap (chartGlueEquiv k hr1).toRingEquiv.toRingHom (n + 1))
        (Ideal.map (truncMap (algebraMap P A) (n + 1)) I₀') =
      Ideal.map (truncMap (algebraMap P B) (n + 1)) I₁' := by
  intro P hr1 A B
  let xLast : P := MvPolynomial.X (chart0Last hr1)
  let yZero : P := MvPolynomial.X (chart1Zero hr1)
  let eGlue := (chartGlueEquiv k hr1).toRingEquiv
  let IA : Ideal A := Ideal.map (algebraMap P A) (combIdeal0 C)
  let IB : Ideal B := Ideal.map (algebraMap P B) (combIdeal1 C)
  have heGlue_I : Ideal.map eGlue.toRingHom IA = IB := map_combIdeal0_chartGlueEquiv hr1 C
  let w : CoverIdx r s × CoverIdx r s → B := overlapElem hr C
  let L₀ : Ideal (TruncPoly B (n + 1)) :=
    Ideal.map (truncMap eGlue.toRingHom (n + 1)) (Ideal.map (truncMap (algebraMap P A) (n + 1)) J₀)
  let L₁ : Ideal (TruncPoly B (n + 1)) := Ideal.map (truncMap (algebraMap P B) (n + 1)) J₁
  let L₀' : Ideal (TruncPoly B (n + 1)) :=
    Ideal.map (truncMap eGlue.toRingHom (n + 1)) (Ideal.map (truncMap (algebraMap P A) (n + 1)) I₀')
  let L₁' : Ideal (TruncPoly B (n + 1)) := Ideal.map (truncMap (algebraMap P B) (n + 1)) I₁'
  have hglue_L : Ideal.map (truncProj B n) L₀ = Ideal.map (truncProj B n) L₁ := hglue_prev'
  have hL₀'_proj : Ideal.map (truncProj B n) L₀ = Ideal.map (truncProj B n) L₀' := by
    dsimp only [L₀, L₀']
    rw [map_truncProj_map_truncMap, map_truncProj_map_truncMap, hI₀'_proj,
      ← map_truncProj_map_truncMap, ← map_truncProj_map_truncMap]
  have hL₁'_proj : Ideal.map (truncProj B n) L₁ = Ideal.map (truncProj B n) L₁' := by
    dsimp only [L₁, L₁']
    rw [map_truncProj_map_truncMap, hI₁'_proj, ← map_truncProj_map_truncMap]
  have hL₀'_base : Ideal.map (truncToBase B (n + 1)) L₀' = IB := by
    dsimp only [L₀']
    rw [map_truncToBase_map_truncMap, map_truncToBase_map_truncMap, hI₀'_base, heGlue_I]
  have hL₁'_base : Ideal.map (truncToBase B (n + 1)) L₁' = IB := by
    dsimp only [L₁']
    rw [map_truncToBase_map_truncMap, hI₁'_base]
  have htr_eq : transportNormal eGlue heGlue_I (restrictNormalAway (combIdeal0 C) xLast ν₀) =
      ξ + restrictNormalAway (combIdeal1 C) yZero ν₁ :=
    sub_eq_iff_eq_add.mp hsplit
  refine eq_of_map_truncMap_away_eq IB w (comb_overlap_sup_eq_top hr C) (n + 1) L₀' L₁'
    hL₀'_base.ge hL₁'_base.ge fun p ↦ ?_
  have hL₀_w := overlapMap0_regSeq hr C p (hJ₀_reg p.2)
  have hL₁_w := overlapMap1_regSeq hr C p (hJ₁_reg p.1)
  have hL₀'w := overlapMap0_regSeq hr C p (hI₀'_reg p.2)
  have hL₁'w := overlapMap1_regSeq hr C p (hI₁'_reg p.1)
  have hagree_p : Ideal.map (truncProj _ n)
        (Ideal.map (truncMap (algebraMap B (Localization.Away (w p))) (n + 1)) L₀) =
      Ideal.map (truncProj _ n)
        (Ideal.map (truncMap (algebraMap B (Localization.Away (w p))) (n + 1)) L₁) := by
    rw [map_truncProj_map_truncMap _ n L₀, map_truncProj_map_truncMap _ n L₁, hglue_L]
  have ha0 : Ideal.map (truncProj _ n)
        (Ideal.map (truncMap (algebraMap B (Localization.Away (w p))) (n + 1)) L₀) =
      Ideal.map (truncProj _ n)
        (Ideal.map (truncMap (algebraMap B (Localization.Away (w p))) (n + 1)) L₀') := by
    rw [map_truncProj_map_truncMap _ n L₀, map_truncProj_map_truncMap _ n L₀', hL₀'_proj]
  have ha1 : Ideal.map (truncProj _ n)
        (Ideal.map (truncMap (algebraMap B (Localization.Away (w p))) (n + 1)) L₁) =
      Ideal.map (truncProj _ n)
        (Ideal.map (truncMap (algebraMap B (Localization.Away (w p))) (n + 1)) L₁') := by
    rw [map_truncProj_map_truncMap _ n L₁, map_truncProj_map_truncMap _ n L₁', hL₁'_proj]
  have ha01' : Ideal.map (truncProj _ n)
        (Ideal.map (truncMap (algebraMap B (Localization.Away (w p))) (n + 1)) L₀') =
      Ideal.map (truncProj _ n)
        (Ideal.map (truncMap (algebraMap B (Localization.Away (w p))) (n + 1)) L₁') :=
    ha0.symm.trans (hagree_p.trans ha1)
  refine eq_of_normalDiff_eq_zero hL₀'w.isKoszulLift hL₁'w.isKoszulLift ha01' ?_
  have hnd0 := overlap_normalDiff_chart0 hr C p J₀ I₀' (hJ₀_reg p.2) (hI₀'_reg p.2) hI₀'_proj
    ν₀ (hI₀'_nd p.2) ha0
  have hnd1 := overlap_normalDiff_chart1 hr C p J₁ I₁' (hJ₁_reg p.1) (hI₁'_reg p.1) hI₁'_proj
    ν₁ (hI₁'_nd p.1) ha1
  have hsum1 := normalDiff_add hL₀_w.isKoszulLift hL₀'w.isKoszulLift hL₁'w.isKoszulLift
    ha0 ha01'
  have hsum2 := normalDiff_add hL₀_w.isKoszulLift hL₁_w.isKoszulLift hL₁'w.isKoszulLift
    hagree_p ha1
  have heq := hsum1.trans hsum2.symm
  rw [hnd0, hnd1, ← hξ_loc p hagree_p, ← restrictNormalAway_add, htr_eq] at heq
  exact add_left_cancel (heq.trans (add_zero _).symm)

/-- Given two chart lifts `(J₀, J₁)` at order `n + 1` that agree mod `ε^(n+1)` on `U₀₁`, and a
pair `(ν₀, ν₁)` of global normal sections splitting the overlap obstruction, shifting `(J₀, J₁)`
by `(ν₀, ν₁)` produces lifts `(I₀', I₁')` that glue strictly on `U₀₁`. -/
private theorem comb_shift_glue_eq [IsAlgClosed k] (hr : 2 ≤ r) (C : RationalComb k r s)
    {n : ℕ}
    (J₀ J₁ : Ideal (TruncPoly (MvPolynomial (Fin r) k) (n + 1)))
    (hJ₀_base : Ideal.map (truncToBase (MvPolynomial (Fin r) k) (n + 1)) J₀ = combIdeal0 C)
    (hJ₁_base : Ideal.map (truncToBase (MvPolynomial (Fin r) k) (n + 1)) J₁ = combIdeal1 C)
    (hJ₀_reg : ∀ u : CoverIdx r s,
      IsRegSeqLift
        (Ideal.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (coverElem0 hr C u))) (combIdeal0 C)) (n + 1)
        (Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (coverElem0 hr C u))) (n + 1)) J₀))
    (hJ₁_reg : ∀ u : CoverIdx r s,
      IsRegSeqLift
        (Ideal.map (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (coverElem1 hr C u))) (combIdeal1 C)) (n + 1)
        (Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (coverElem1 hr C u))) (n + 1)) J₁))
    (hglue_prev :
      Ideal.map (truncProj (Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
          MvPolynomial (Fin r) k)) n)
        (Ideal.map (truncMap (chartGlueEquiv k (Nat.le_of_succ_le hr)).toRingHom (n + 1))
          (Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
            (Localization.Away (MvPolynomial.X (chart0Last (Nat.le_of_succ_le hr)) :
              MvPolynomial (Fin r) k))) (n + 1)) J₀)) =
      Ideal.map (truncProj (Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
          MvPolynomial (Fin r) k)) n)
        (Ideal.map (truncMap (algebraMap (MvPolynomial (Fin r) k)
          (Localization.Away (MvPolynomial.X (chart1Zero (Nat.le_of_succ_le hr)) :
            MvPolynomial (Fin r) k))) (n + 1)) J₁)) :
    let P := MvPolynomial (Fin r) k
    have hr1 : 1 ≤ r := Nat.le_of_succ_le hr
    let xLast : P := MvPolynomial.X (chart0Last hr1)
    let yZero : P := MvPolynomial.X (chart1Zero hr1)
    let eGlue := (chartGlueEquiv k hr1).toRingEquiv
    ∃ ξ : Ideal.map (algebraMap P (Localization.Away yZero)) (combIdeal1 C)
        →ₗ[Localization.Away yZero]
        (Localization.Away yZero ⧸
          Ideal.map (algebraMap P (Localization.Away yZero)) (combIdeal1 C)),
      (J₀ = Ideal.map (truncC P (n + 1)) (combIdeal0 C) →
        J₁ = Ideal.map (truncC P (n + 1)) (combIdeal1 C) → ξ = 0) ∧
      ∀ (ν₀ : combIdeal0 C →ₗ[P] (P ⧸ combIdeal0 C))
        (ν₁ : combIdeal1 C →ₗ[P] (P ⧸ combIdeal1 C)),
        transportNormal eGlue (map_combIdeal0_chartGlueEquiv hr1 C)
            (restrictNormalAway (combIdeal0 C) xLast ν₀) -
          restrictNormalAway (combIdeal1 C) yZero ν₁ = ξ →
        ∃ (I₀' I₁' : Ideal (TruncPoly P (n + 1))),
          Ideal.map (truncProj P n) J₀ = Ideal.map (truncProj P n) I₀' ∧
          Ideal.map (truncProj P n) J₁ = Ideal.map (truncProj P n) I₁' ∧
          Ideal.map (truncToBase P (n + 1)) I₀' = combIdeal0 C ∧
          Ideal.map (truncToBase P (n + 1)) I₁' = combIdeal1 C ∧
          (∀ u : CoverIdx r s,
            IsRegSeqLift (Ideal.map (algebraMap P (Localization.Away (coverElem0 hr C u)))
              (combIdeal0 C)) (n + 1)
              (Ideal.map (truncMap (algebraMap P (Localization.Away (coverElem0 hr C u)))
                (n + 1)) I₀')) ∧
          (∀ u : CoverIdx r s,
            IsRegSeqLift (Ideal.map (algebraMap P (Localization.Away (coverElem1 hr C u)))
              (combIdeal1 C)) (n + 1)
              (Ideal.map (truncMap (algebraMap P (Localization.Away (coverElem1 hr C u)))
                (n + 1)) I₁')) ∧
          Ideal.map (truncMap (chartGlueEquiv k hr1).toRingHom (n + 1))
              (Ideal.map (truncMap (algebraMap P (Localization.Away xLast)) (n + 1)) I₀') =
            Ideal.map (truncMap (algebraMap P (Localization.Away yZero)) (n + 1)) I₁' ∧
          (∀ (u : CoverIdx r s)
            (hI₀'u : IsRegSeqLift (Ideal.map (algebraMap P (Localization.Away (coverElem0 hr C u)))
              (combIdeal0 C)) (n + 1)
              (Ideal.map (truncMap (algebraMap P (Localization.Away (coverElem0 hr C u)))
                (n + 1)) I₀'))
            (ha : Ideal.map (truncProj (Localization.Away (coverElem0 hr C u)) n)
                (Ideal.map (truncMap (algebraMap P (Localization.Away (coverElem0 hr C u)))
                  (n + 1)) J₀) =
              Ideal.map (truncProj (Localization.Away (coverElem0 hr C u)) n)
                (Ideal.map (truncMap (algebraMap P (Localization.Away (coverElem0 hr C u)))
                  (n + 1)) I₀')),
            normalDiff (hJ₀_reg u).isKoszulLift hI₀'u.isKoszulLift ha =
              restrictNormalAway (combIdeal0 C) (coverElem0 hr C u) ν₀) := by
  intro P hr1 xLast yZero eGlue
  let A := Localization.Away xLast
  let B := Localization.Away yZero
  let IB : Ideal B := Ideal.map (algebraMap P B) (combIdeal1 C)
  have hGlueHom : (chartGlueEquiv k hr1).toRingHom = eGlue.toRingHom := RingHom.ext fun _ ↦ rfl
  have hglue_prev' :
      Ideal.map (truncProj B n)
          (Ideal.map (truncMap eGlue.toRingHom (n + 1))
            (Ideal.map (truncMap (algebraMap P A) (n + 1)) J₀)) =
        Ideal.map (truncProj B n)
          (Ideal.map (truncMap (algebraMap P B) (n + 1)) J₁) := by
    rw [← hGlueHom]; exact hglue_prev
  let L₀ : Ideal (TruncPoly B (n + 1)) :=
    Ideal.map (truncMap eGlue.toRingHom (n + 1))
      (Ideal.map (truncMap (algebraMap P A) (n + 1)) J₀)
  let L₁ : Ideal (TruncPoly B (n + 1)) :=
    Ideal.map (truncMap (algebraMap P B) (n + 1)) J₁
  obtain ⟨ξ, hξ_loc, hξ_zero⟩ := exists_overlap_normalDiff IB (overlapElem hr C)
    (comb_overlap_sup_eq_top hr C) L₀ L₁
    (fun p ↦ overlapMap0_regSeq hr C p (hJ₀_reg p.2))
    (fun p ↦ overlapMap1_regSeq hr C p (hJ₁_reg p.1)) hglue_prev'
  refine ⟨ξ, ?_, ?_⟩
  · intro hJ0_triv hJ1_triv
    apply hξ_zero
    dsimp only [L₀, L₁]
    rw [hJ0_triv, hJ1_triv, map_truncMap_map_truncC, map_truncMap_map_truncC,
      map_truncMap_map_truncC, map_combIdeal0_chartGlueEquiv hr1 C]
  · intro ν₀ ν₁ hsplit
    obtain ⟨I₀', hI₀'_proj, hI₀'_reg, hI₀'_base, hI₀'_nd⟩ :=
      exists_global_shift_of_regSeqCover (combIdeal0 C) (coverElem0 hr C)
        (combIdeal0_sup_cover_eq_top hr C) J₀ hJ₀_base hJ₀_reg ν₀
    obtain ⟨I₁', hI₁'_proj, hI₁'_reg, hI₁'_base, hI₁'_nd⟩ :=
      exists_global_shift_of_regSeqCover (combIdeal1 C) (coverElem1 hr C)
        (combIdeal1_sup_cover_eq_top hr C) J₁ hJ₁_base hJ₁_reg ν₁
    have hL_glue := comb_shifted_overlap_eq hr C J₀ J₁ I₀' I₁' hJ₀_reg hJ₁_reg
      hI₀'_proj hI₁'_proj hI₀'_base hI₁'_base hI₀'_reg hI₁'_reg hglue_prev' ξ hξ_loc
      ν₀ ν₁ hI₀'_nd hI₁'_nd hsplit
    exact ⟨I₀', I₁', hI₀'_proj, hI₁'_proj, hI₀'_base, hI₁'_base, hI₀'_reg, hI₁'_reg,
      by rw [hGlueHom]; exact hL_glue, fun u _ ha ↦ hI₀'_nd u ha⟩

/-- Compatibility invariants for level `n` of the flat Artinian deformation tower of `C`. -/
private def IsCombDeformLevel (hr : 2 ≤ r) (C : RationalComb k r s) (n : ℕ)
    (I₀ I₁ : Ideal (TruncPoly (MvPolynomial (Fin r) k) n)) : Prop :=
  let P := MvPolynomial (Fin r) k
  have hr1 : 1 ≤ r := Nat.le_of_succ_le hr
  Ideal.map (truncToBase P n) I₀ = combIdeal0 C ∧
  Ideal.map (truncToBase P n) I₁ = combIdeal1 C ∧
  (∀ u : CoverIdx r s,
    IsRegSeqLift (Ideal.map (algebraMap P (Localization.Away (coverElem0 hr C u))) (combIdeal0 C)) n
      (Ideal.map (truncMap (algebraMap P (Localization.Away (coverElem0 hr C u))) n) I₀)) ∧
  (∀ u : CoverIdx r s,
    IsRegSeqLift (Ideal.map (algebraMap P (Localization.Away (coverElem1 hr C u))) (combIdeal1 C)) n
      (Ideal.map (truncMap (algebraMap P (Localization.Away (coverElem1 hr C u))) n) I₁)) ∧
  Ideal.map (truncMap (chartGlueEquiv k hr1).toRingHom n)
      (Ideal.map (truncMap (algebraMap P (Localization.Away (MvPolynomial.X (chart0Last hr1) : P)))
        n) I₀) =
    Ideal.map (truncMap (algebraMap P (Localization.Away (MvPolynomial.X (chart1Zero hr1) : P)))
      n) I₁

/-- **Complete flat Artinian deformation tower for the aligned rational comb**:
constructs compatible ideals `(I₀ n, I₁ n)` in `TruncPoly (MvPolynomial (Fin r) k) n` for all
`n : ℕ` with:
- base reduction `I₀ 0 = map (truncC P 0) (combIdeal0 C)` and similarly for `I₁ 0`;
- projection compatibility `map (truncProj P n) (Iᵢ (n + 1)) = Iᵢ n`;
- local regular-sequence flatness on `coverElem0` and `coverElem1`;
- strict gluing across `chartGlueEquiv` on `U₀₁`;
- explicit first-order node smoothing `a * b + ε * q ∈ I₀ 1|_{sNode0}` with `evNodePt0 q = 1`
  at every node `(i, m)`. -/
theorem exists_comb_flatDeformTower [IsAlgClosed k] (hr : 2 ≤ r) (C : RationalComb k r s) :
    let P := MvPolynomial (Fin r) k
    have hr1 : 1 ≤ r := Nat.le_of_succ_le hr
    ∃ (I₀ I₁ : ∀ n : ℕ, Ideal (TruncPoly P n)),
      I₀ 0 = Ideal.map (truncC P 0) (combIdeal0 C) ∧
      I₁ 0 = Ideal.map (truncC P 0) (combIdeal1 C) ∧
      (∀ n, Ideal.map (truncProj P n) (I₀ (n + 1)) = I₀ n) ∧
      (∀ n, Ideal.map (truncProj P n) (I₁ (n + 1)) = I₁ n) ∧
      (∀ n, Ideal.map (truncToBase P n) (I₀ n) = combIdeal0 C) ∧
      (∀ n, Ideal.map (truncToBase P n) (I₁ n) = combIdeal1 C) ∧
      (∀ n u,
        IsRegSeqLift
          (Ideal.map (algebraMap P (Localization.Away (coverElem0 hr C u))) (combIdeal0 C)) n
          (Ideal.map (truncMap (algebraMap P (Localization.Away (coverElem0 hr C u))) n) (I₀ n))) ∧
      (∀ n u,
        IsRegSeqLift
          (Ideal.map (algebraMap P (Localization.Away (coverElem1 hr C u))) (combIdeal1 C)) n
          (Ideal.map (truncMap (algebraMap P (Localization.Away (coverElem1 hr C u))) n) (I₁ n))) ∧
      (∀ n,
        Ideal.map (truncMap (chartGlueEquiv k hr1).toRingHom n)
            (Ideal.map (truncMap (algebraMap P
              (Localization.Away (MvPolynomial.X (chart0Last hr1) : P))) n) (I₀ n)) =
          Ideal.map (truncMap (algebraMap P
            (Localization.Away (MvPolynomial.X (chart1Zero hr1) : P))) n) (I₁ n)) ∧
      (∀ (i : Fin s) (m : Fin (r + 2)),
        ∃ (h : TruncPoly (Localization.Away (sNode0 hr C i m)) 1)
          (q : Localization.Away (sNode0 hr C i m)),
          h ∈ Ideal.map (truncMap (algebraMap P (Localization.Away (sNode0 hr C i m))) 1) (I₀ 1) ∧
          h = truncC (Localization.Away (sNode0 hr C i m)) 1
                (algebraMap P (Localization.Away (sNode0 hr C i m))
                  (nodeA0 hr C i m * nodeB0 hr C i m)) +
            truncEps (Localization.Away (sNode0 hr C i m)) 1 *
              truncC (Localization.Away (sNode0 hr C i m)) 1 q ∧
          evNodePt0 hr C i m q = 1) := by
  classical
  intro P hr1
  let xLast : P := MvPolynomial.X (chart0Last hr1)
  let yZero : P := MvPolynomial.X (chart1Zero hr1)
  let eGlue := (chartGlueEquiv k hr1).toRingEquiv
  have hGlueHom : (chartGlueEquiv k hr1).toRingHom = eGlue.toRingHom := RingHom.ext fun _ ↦ rfl
  -- Level `n` helper: trivial lift satisfies `IsCombDeformLevel`.
  have htriv_level : ∀ n : ℕ,
      IsCombDeformLevel hr C n
        (Ideal.map (truncC P n) (combIdeal0 C))
        (Ideal.map (truncC P n) (combIdeal1 C)) := fun n ↦ by
    refine ⟨?_, ?_, fun u ↦ ?_, fun u ↦ ?_, ?_⟩
    · rw [Ideal.map_map]
      have h : (truncToBase P n).comp (truncC P n) = RingHom.id P :=
        RingHom.ext (truncToBase_truncC n)
      rw [h, Ideal.map_id]
    · rw [Ideal.map_map]
      have h : (truncToBase P n).comp (truncC P n) = RingHom.id P :=
        RingHom.ext (truncToBase_truncC n)
      rw [h, Ideal.map_id]
    · rw [Ideal.map_map]
      have h : (truncMap (algebraMap P (Localization.Away (coverElem0 hr C u))) n).comp
            (truncC P n) =
          (truncC _ n).comp (algebraMap P (Localization.Away (coverElem0 hr C u))) :=
        RingHom.ext fun f ↦ truncMap_truncC _ n f
      rw [h, ← Ideal.map_map]
      exact IsRegSeqLift.trivial (coverGen0 hr C u) (isRegSeq_coverGen0 hr C u)
        (map_combIdeal0_coverElem0 hr C u).symm n
    · rw [Ideal.map_map]
      have h : (truncMap (algebraMap P (Localization.Away (coverElem1 hr C u))) n).comp
            (truncC P n) =
          (truncC _ n).comp (algebraMap P (Localization.Away (coverElem1 hr C u))) :=
        RingHom.ext fun f ↦ truncMap_truncC _ n f
      rw [h, ← Ideal.map_map]
      exact IsRegSeqLift.trivial (coverGen1 hr C u) (isRegSeq_coverGen1 hr C u)
        (map_combIdeal1_coverElem1 hr C u).symm n
    · rw [hGlueHom, Ideal.map_map, Ideal.map_map, Ideal.map_map]
      have h0 : ((truncMap eGlue.toRingHom n).comp
          (truncMap (algebraMap P (Localization.Away xLast)) n)).comp (truncC P n) =
          (truncC _ n).comp (eGlue.toRingHom.comp (algebraMap P (Localization.Away xLast))) :=
        RingHom.ext fun f ↦ by
          change truncMap eGlue.toRingHom n
              (truncMap (algebraMap P (Localization.Away xLast)) n (truncC P n f)) =
            truncC _ n (eGlue.toRingHom (algebraMap P (Localization.Away xLast) f))
          rw [truncMap_truncC, truncMap_truncC]
      have h1 : (truncMap (algebraMap P (Localization.Away yZero)) n).comp (truncC P n) =
          (truncC _ n).comp (algebraMap P (Localization.Away yZero)) :=
        RingHom.ext fun f ↦ truncMap_truncC _ n f
      rw [h0, h1, ← Ideal.map_map, ← Ideal.map_map, ← Ideal.map_map, ← hGlueHom,
        map_combIdeal0_chartGlueEquiv hr1 C]
  -- Level `n = 0`: trivial base thickening.
  let base0 : { p : Ideal (TruncPoly P 0) × Ideal (TruncPoly P 0) //
      IsCombDeformLevel hr C 0 p.1 p.2 } :=
    ⟨(Ideal.map (truncC P 0) (combIdeal0 C), Ideal.map (truncC P 0) (combIdeal1 C)),
      htriv_level 0⟩
  -- Level `n = 1`: shift the trivial order-1 lift by `exists_global_nodeSmoothing_normal`.
  have hbase1_ex : ∃ (p1 : Ideal (TruncPoly P 1) × Ideal (TruncPoly P 1)),
      IsCombDeformLevel hr C 1 p1.1 p1.2 ∧
      Ideal.map (truncProj P 0) p1.1 = base0.1.1 ∧
      Ideal.map (truncProj P 0) p1.2 = base0.1.2 ∧
      ∀ (i : Fin s) (m : Fin (r + 2)),
        ∃ (h : TruncPoly (Localization.Away (sNode0 hr C i m)) 1)
          (q : Localization.Away (sNode0 hr C i m)),
          h ∈ Ideal.map (truncMap (algebraMap P (Localization.Away (sNode0 hr C i m))) 1) p1.1 ∧
          h = truncC (Localization.Away (sNode0 hr C i m)) 1
                (algebraMap P (Localization.Away (sNode0 hr C i m))
                  (nodeA0 hr C i m * nodeB0 hr C i m)) +
            truncEps (Localization.Away (sNode0 hr C i m)) 1 *
              truncC (Localization.Away (sNode0 hr C i m)) 1 q ∧
          evNodePt0 hr C i m q = 1 := by
    obtain ⟨hb0, hb1, hr0, hr1_triv, hgl1⟩ := htriv_level 1
    obtain ⟨ξ, hξ_triv, hshift⟩ := comb_shift_glue_eq hr C
      (Ideal.map (truncC P 1) (combIdeal0 C)) (Ideal.map (truncC P 1) (combIdeal1 C))
      hb0 hb1 hr0 hr1_triv (by rw [hgl1])
    have hξ0 : ξ = 0 := hξ_triv rfl rfl
    obtain ⟨ν₀, ν₁, hν_glue, hν_node⟩ := exists_global_nodeSmoothing_normal hr C
    obtain ⟨I₀1, I₁1, hp0, hp1, h1b0, h1b1, h1r0, h1r1, h1gl, h1nd⟩ :=
      hshift ν₀ ν₁ (by rw [hξ0, hν_glue, sub_self])
    have hproj_triv : ∀ (K : Ideal P),
        Ideal.map (truncProj P 0) (Ideal.map (truncC P 1) K) = Ideal.map (truncC P 0) K :=
      fun K ↦ by
        rw [Ideal.map_map]
        have h : (truncProj P 0).comp (truncC P 1) = truncC P 0 :=
          RingHom.ext fun f ↦ truncProj_truncC 0 f
        rw [h]
    refine ⟨(I₀1, I₁1), ⟨h1b0, h1b1, h1r0, h1r1, h1gl⟩,
      hp0.symm.trans (hproj_triv (combIdeal0 C)),
      hp1.symm.trans (hproj_triv (combIdeal1 C)), fun i m ↦ ?_⟩
    -- Extract the first-order node-smoothing equation at `(i, m)`.
    let S := Localization.Away (sNode0 hr C i m)
    let IS : Ideal S := Ideal.map (algebraMap P S) (combIdeal0 C)
    let u : CoverIdx r s := Sum.inr (i, m)
    let a₀ : S := algebraMap P S (nodeA0 hr C i m * nodeB0 hr C i m)
    have ha₀_mem : a₀ ∈ IS := nodeA0_mul_nodeB0_mem_I_S hr C i m
    let I_triv_S : Ideal (TruncPoly S 1) :=
      Ideal.map (truncMap (algebraMap P S) 1) (Ideal.map (truncC P 1) (combIdeal0 C))
    let I_def_S : Ideal (TruncPoly S 1) :=
      Ideal.map (truncMap (algebraMap P S) 1) I₀1
    have hI_triv_eq : I_triv_S = Ideal.map (truncC S 1) IS := by
      dsimp only [I_triv_S, IS]
      rw [Ideal.map_map, Ideal.map_map]
      have h : (truncMap (algebraMap P S) 1).comp (truncC P 1) =
          (truncC S 1).comp (algebraMap P S) :=
        RingHom.ext fun f ↦ truncMap_truncC _ 1 f
      rw [h]
    have hproj_S : Ideal.map (truncProj S 0) I_triv_S = Ideal.map (truncProj S 0) I_def_S := by
      dsimp only [I_triv_S, I_def_S]
      have hcomm : (truncProj S 0).comp (truncMap (algebraMap P S) 1) =
          (truncMap (algebraMap P S) 0).comp (truncProj P 0) :=
        RingHom.ext fun x ↦ truncProj_truncMap _ 0 x
      rw [Ideal.map_map, hcomm, ← Ideal.map_map, hp0, Ideal.map_map, ← hcomm, ← Ideal.map_map]
    have hnd_u := h1nd u (h1r0 u) hproj_S
    have hsurj : Function.Surjective (truncToBase S 1) :=
      fun x ↦ ⟨truncC S 1 x, truncToBase_truncC 1 x⟩
    have ha₀_mem' : a₀ ∈ Ideal.map (truncToBase S 1) I_def_S := by
      have hbase_u : Ideal.map (truncToBase S 1) I_def_S = IS := (h1r0 u).map_truncToBase
      rw [hbase_u]
      exact ha₀_mem
    obtain ⟨g, hg_mem, hg_base⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp ha₀_mem'
    obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective
      (restrictNormalAway (combIdeal0 C) (sNode0 hr C i m) ν₀ ⟨a₀, ha₀_mem⟩)
    have hsub_triv : g - truncEps S 1 ^ 1 * truncC S 1 d ∈ I_triv_S := by
      have hspec := normalDiff_spec (hr0 u).isKoszulLift (h1r0 u).isKoszulLift hproj_S g hg_mem d
      rw [hnd_u] at hspec
      have harg : (⟨truncToBase (Localization.Away (coverElem0 hr C u)) (0 + 1) g,
          (h1r0 u).isKoszulLift.map_truncToBase ▸ Ideal.mem_map_of_mem _ hg_mem⟩ :
          Ideal.map (algebraMap P (Localization.Away (coverElem0 hr C u))) (combIdeal0 C)) =
          ⟨a₀, ha₀_mem⟩ := Subtype.ext hg_base
      rw [harg] at hspec
      exact hspec.mp hd
    let f : TruncPoly S 1 := g - truncEps S 1 * truncC S 1 d - truncC S 1 a₀
    have hf_triv : f ∈ I_triv_S := by
      dsimp only [f]
      rw [pow_one] at hsub_triv
      exact Ideal.sub_mem I_triv_S hsub_triv (hI_triv_eq ▸ Ideal.mem_map_of_mem _ ha₀_mem)
    have hf_proj : truncProj S 0 f = 0 := by
      rw [← truncC_truncToBase_zero (truncProj S 0 f), truncToBase_comp_truncProj]
      have h0 : truncToBase S 1 f = 0 := by
        dsimp only [f]
        simp [hg_base]
      rw [h0, map_zero]
    obtain ⟨c, hc⟩ := (truncProj_eq_zero_iff 0 f).mp hf_proj
    have hc_IS : c ∈ IS :=
      ((hr0 u).isKoszulLift.eps_pow_mul_mem_iff c).mp (hc ▸ hf_triv)
    refine ⟨g, d + c, hg_mem, ?_, ?_⟩
    · rw [pow_one] at hc
      have hfg : g = truncC S 1 a₀ + truncEps S 1 * truncC S 1 d + f := by dsimp only [f]; ring
      rw [hfg, hc, map_add, mul_add]
      ring
    · have hc_ev : evNodePt0 hr C i m c = 0 := by
        rw [← evalAtNodePt0_mk hr C i m c, Ideal.Quotient.eq_zero_iff_mem.mpr hc_IS, map_zero]
      have hd_ev : evNodePt0 hr C i m d = 1 := by
        rw [← evalAtNodePt0_mk hr C i m d, hd]
        exact hν_node i m
      rw [map_add, hd_ev, hc_ev, add_zero]
  let p1 := hbase1_ex.choose
  have hp1_spec := hbase1_ex.choose_spec
  let base1 : { p : Ideal (TruncPoly P 1) × Ideal (TruncPoly P 1) //
      IsCombDeformLevel hr C 1 p.1 p.2 } := ⟨p1, hp1_spec.1⟩
  -- Inductive step `n → n + 1` for arbitrary `n`.
  have hstep_ex : ∀ (n : ℕ)
      (p : { q : Ideal (TruncPoly P n) × Ideal (TruncPoly P n) //
        IsCombDeformLevel hr C n q.1 q.2 }),
      ∃ q' : Ideal (TruncPoly P (n + 1)) × Ideal (TruncPoly P (n + 1)),
        IsCombDeformLevel hr C (n + 1) q'.1 q'.2 ∧
        Ideal.map (truncProj P n) q'.1 = p.1.1 ∧
        Ideal.map (truncProj P n) q'.2 = p.1.2 := fun n p ↦ by
    obtain ⟨hb0, hb1, hr0, hr1_lvl, hgl⟩ := p.2
    obtain ⟨J₀, hJ₀_proj, hJ₀_base, hJ₀_reg⟩ :=
      exists_affine_lift_succ (combIdeal0 C) (coverElem0 hr C)
        (combIdeal0_sup_cover_eq_top hr C) (fun _ ↦ r - 1) (coverGen0 hr C)
        (isRegSeq_coverGen0 hr C) (fun u ↦ (map_combIdeal0_coverElem0 hr C u).symm)
        p.1.1 hb0 hr0
    obtain ⟨J₁, hJ₁_proj, hJ₁_base, hJ₁_reg⟩ :=
      exists_affine_lift_succ (combIdeal1 C) (coverElem1 hr C)
        (combIdeal1_sup_cover_eq_top hr C) (fun _ ↦ r - 1) (coverGen1 hr C)
        (isRegSeq_coverGen1 hr C) (fun u ↦ (map_combIdeal1_coverElem1 hr C u).symm)
        p.1.2 hb1 hr1_lvl
    have hglue_prev :
        Ideal.map (truncProj (Localization.Away yZero) n)
            (Ideal.map (truncMap (chartGlueEquiv k hr1).toRingHom (n + 1))
              (Ideal.map (truncMap (algebraMap P (Localization.Away xLast)) (n + 1)) J₀)) =
          Ideal.map (truncProj (Localization.Away yZero) n)
            (Ideal.map (truncMap (algebraMap P (Localization.Away yZero)) (n + 1)) J₁) := by
      have hcomm0 : ((truncProj (Localization.Away yZero) n).comp
            (truncMap (chartGlueEquiv k hr1).toRingHom (n + 1))).comp
              (truncMap (algebraMap P (Localization.Away xLast)) (n + 1)) =
          ((truncMap (chartGlueEquiv k hr1).toRingHom n).comp
            (truncMap (algebraMap P (Localization.Away xLast)) n)).comp (truncProj P n) :=
        RingHom.ext fun x ↦ by simp only [RingHom.comp_apply, truncProj_truncMap]
      have hcomm1 : (truncProj (Localization.Away yZero) n).comp
            (truncMap (algebraMap P (Localization.Away yZero)) (n + 1)) =
          (truncMap (algebraMap P (Localization.Away yZero)) n).comp (truncProj P n) :=
        RingHom.ext fun x ↦ truncProj_truncMap _ n x
      rw [Ideal.map_map, Ideal.map_map, Ideal.map_map, hcomm0, hcomm1,
        ← Ideal.map_map, ← Ideal.map_map, ← Ideal.map_map, hJ₀_proj, hJ₁_proj, hgl]
    obtain ⟨ξ, _, hshift⟩ := comb_shift_glue_eq hr C J₀ J₁ hJ₀_base hJ₁_base hJ₀_reg hJ₁_reg
      hglue_prev
    obtain ⟨ν₀, ν₁, hsplit⟩ := exists_cech_normal_split hr C ξ
    obtain ⟨I₀', I₁', hp0, hp1, h'b0, h'b1, h'r0, h'r1, h'gl, _⟩ := hshift ν₀ ν₁ hsplit
    exact ⟨(I₀', I₁'), ⟨h'b0, h'b1, h'r0, h'r1, h'gl⟩,
      hp0.symm.trans hJ₀_proj, hp1.symm.trans hJ₁_proj⟩
  -- Assemble the full tower `tower : ∀ n, ...` with `tower 0 = base0` and `tower 1 = base1`.
  let T (n : ℕ) := { q : Ideal (TruncPoly P n) × Ideal (TruncPoly P n) //
    IsCombDeformLevel hr C n q.1 q.2 }
  let step : ∀ n : ℕ, T n → T (n + 1) := fun n prev ↦
    match n with
    | 0 => base1
    | m + 1 => ⟨(hstep_ex (m + 1) prev).choose, (hstep_ex (m + 1) prev).choose_spec.1⟩
  let tower : ∀ n : ℕ, T n := Nat.rec base0 step
  refine ⟨fun n ↦ (tower n).1.1, fun n ↦ (tower n).1.2, rfl, rfl,
    fun n ↦ ?_, fun n ↦ ?_,
    fun n ↦ (tower n).2.1, fun n ↦ (tower n).2.2.1,
    fun n u ↦ (tower n).2.2.2.1 u, fun n u ↦ (tower n).2.2.2.2.1 u,
    fun n ↦ (tower n).2.2.2.2.2, hp1_spec.2.2.2⟩
  · cases n with
    | zero => exact hp1_spec.2.1
    | succ m => exact (hstep_ex (m + 1) (tower (m + 1))).choose_spec.2.1
  · cases n with
    | zero => exact hp1_spec.2.2.1
    | succ m => exact (hstep_ex (m + 1) (tower (m + 1))).choose_spec.2.2

end CombGlobalDeformation

end AlgebraicGeometry
