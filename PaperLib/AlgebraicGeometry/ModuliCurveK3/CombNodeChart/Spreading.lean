module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombNodeTangent

import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombNodeChart.LocalRegSeq

/-!
# Spreading Out Local Node Charts on Rational Combs

Spreads out the at-prime regular-sequence presentations of `combIdeal0 C`, `compIdeal0 C 0`,
`compIdeal0 C i.succ`, and `mvMaxIdeal (nodePt C 0 i m)` at each node `(i, m)` of a
`RationalComb k r s` (`r ≥ 2`) to principal open neighborhoods `D(sNode0 hr C i m)` on chart
`U₀ = {X₀ ≠ 0}`, together with separation from all other nodes and non-incident components.

## Main declarations

* `AlgebraicGeometry.map_eq_of_dvd`, `AlgebraicGeometry.isRegSeq_away_of_dvd`: monotonicity of
  localized ideal equalities and regular sequences under principal-open refinement `s ∣ t`.
* `AlgebraicGeometry.exists_nodeChart0`: existence of spread-out node chart generators `(g, a, b)`
  and denominator `s₀` on `U₀`.
* `AlgebraicGeometry.nodeG0`, `AlgebraicGeometry.nodeA0`, `AlgebraicGeometry.nodeB0`,
  `AlgebraicGeometry.sNode0`, `AlgebraicGeometry.nodeSeq0`, `AlgebraicGeometry.nodeTuple0`:
  chosen local node chart data on `U₀` and their complete localization specifications.
-/

@[expose] public section

open scoped BigOperators Polynomial Matrix

namespace AlgebraicGeometry

section NodeSpreading

open PaperLib.AlgebraicGeometry PaperLib.RingTheory

variable {k : Type*} [Field k] {r s : ℕ}

/-- Spreading out an ideal equality from `Localization.AtPrime P` to `Localization.Away s`
for some `s ∉ P`. -/
private theorem exists_away_eq_of_atPrime {A : Type*} [CommRing A] [IsNoetherianRing A]
    {P : Ideal A} [P.IsPrime] {I J : Ideal A} (hJI : J ≤ I)
    (heq : Ideal.map (algebraMap A (Localization.AtPrime P)) I =
      Ideal.map (algebraMap A (Localization.AtPrime P)) J) :
    ∃ s ∉ P, Ideal.map (algebraMap A (Localization.Away s)) I =
      Ideal.map (algebraMap A (Localization.Away s)) J := by
  classical
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian I
  have hex : ∀ x : S, ∃ u ∉ P, u * x.1 ∈ J := by
    intro ⟨x, hx⟩
    have hmem : algebraMap A (Localization.AtPrime P) x ∈
        Ideal.map (algebraMap A (Localization.AtPrime P)) J :=
      heq ▸ Ideal.mem_map_of_mem _ (hS ▸ Ideal.subset_span hx)
    rw [IsLocalization.mem_map_algebraMap_iff P.primeCompl] at hmem
    obtain ⟨⟨⟨y, hy⟩, ⟨u₁, hu₁⟩⟩, hxy⟩ := hmem
    dsimp only at hxy
    have hxy' : algebraMap A (Localization.AtPrime P) (x * u₁) = algebraMap _ _ y := by
      rw [map_mul]; exact hxy
    rw [IsLocalization.eq_iff_exists P.primeCompl] at hxy'
    obtain ⟨⟨u₂, hu₂⟩, hu2⟩ := hxy'
    dsimp only at hu2
    refine ⟨u₂ * u₁, P.primeCompl.mul_mem hu₂ hu₁, ?_⟩
    have : u₂ * u₁ * x = u₂ * y := by calc u₂ * u₁ * x = u₂ * (x * u₁) := by ring
      _ = u₂ * y := hu2
    rw [this]
    exact Ideal.mul_mem_left J u₂ hy
  choose u hu_nmem hu_mul using hex
  let s : A := ∏ x ∈ S.attach, u x
  have hs_nmem : s ∉ P := by
    have : s ∈ P.primeCompl := Submonoid.prod_mem P.primeCompl fun x _ ↦ hu_nmem x
    exact this
  refine ⟨s, hs_nmem, le_antisymm ?_ (Ideal.map_mono hJI)⟩
  rw [← hS, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨x, hx, rfl⟩
  have hmul : s * x ∈ J := by
    have hdvd : u ⟨x, hx⟩ ∣ s := Finset.dvd_prod_of_mem u (Finset.mem_attach S ⟨x, hx⟩)
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, mul_comm (u ⟨x, hx⟩) q, mul_assoc]
    exact Ideal.mul_mem_left J q (hu_mul ⟨x, hx⟩)
  have hmem := Ideal.mem_map_of_mem (algebraMap A (Localization.Away s)) hmul
  have hstep := Ideal.mul_mem_left _ (IsLocalization.Away.invSelf s) hmem
  rwa [map_mul, ← mul_assoc, mul_comm (IsLocalization.Away.invSelf s),
    IsLocalization.Away.mul_invSelf, one_mul] at hstep

/-- Transport an ideal equality from `Localization.Away s` to `Localization.Away t` when `s ∣ t`. -/
theorem map_eq_of_dvd {A : Type*} [CommRing A] {s t : A} (hdvd : s ∣ t)
    {I J : Ideal A}
    (heq : Ideal.map (algebraMap A (Localization.Away s)) I =
      Ideal.map (algebraMap A (Localization.Away s)) J) :
    Ideal.map (algebraMap A (Localization.Away t)) I =
      Ideal.map (algebraMap A (Localization.Away t)) J := by
  obtain ⟨q, rfl⟩ := hdvd
  have hle : ∀ {K L : Ideal A},
      Ideal.map (algebraMap A (Localization.Away s)) K ≤
        Ideal.map (algebraMap A (Localization.Away s)) L →
      Ideal.map (algebraMap A (Localization.Away (s * q))) K ≤
        Ideal.map (algebraMap A (Localization.Away (s * q))) L := fun {K L} hKL ↦ by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    have hmem := hKL (Ideal.mem_map_of_mem (algebraMap A (Localization.Away s)) hx)
    rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers s)] at hmem
    obtain ⟨⟨⟨y, hy⟩, ⟨_, m, rfl⟩⟩, hxy⟩ := hmem
    have hxy' : algebraMap A (Localization.Away s) (x * s ^ m) =
        algebraMap A (Localization.Away s) y := by simpa [map_mul, map_pow] using hxy
    obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
      (IsLocalization.eq_iff_exists (Submonoid.powers s) (Localization.Away s)).mp hxy'
    dsimp only at hk
    have hprod : (s * q) ^ (k + m) * x ∈ L := by
      have : (s * q) ^ (k + m) * x = q ^ (k + m) * (s ^ k * (x * s ^ m)) := by ring
      rw [this, hk]; exact Ideal.mul_mem_left L _ (Ideal.mul_mem_left L _ hy)
    have h1 := Ideal.mem_map_of_mem (algebraMap A (Localization.Away (s * q))) hprod
    have h2 := Ideal.mul_mem_left _ (IsLocalization.Away.invSelf (s * q) ^ (k + m)) h1
    rwa [map_mul, map_pow, ← mul_assoc, ← mul_pow,
      mul_comm (IsLocalization.Away.invSelf (s * q)),
      IsLocalization.Away.mul_invSelf, one_pow, one_mul] at h2
  exact le_antisymm (hle heq.le) (hle heq.ge)

/-- Transport `IsRegSeq` from `Localization.Away s` to `Localization.Away t` when `s ∣ t`. -/
theorem isRegSeq_away_of_dvd {A : Type*} [CommRing A] {m : ℕ} {h : Fin m → A}
    {s t : A} (hdvd : s ∣ t)
    (hreg : IsRegSeq (algebraMap A (Localization.Away s) ∘ h)) :
    IsRegSeq (algebraMap A (Localization.Away t) ∘ h) := by
  obtain ⟨q, rfl⟩ := hdvd
  let B := Localization.Away s
  let qB : B := algebraMap A B q
  let C := Localization.Away qB
  let D := Localization.Away (s * q)
  have hunit_s : IsUnit (algebraMap A D s) :=
    isUnit_of_mul_isUnit_left
      (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (s * q))
  have hunit_q : IsUnit (algebraMap A D q) :=
    isUnit_of_mul_isUnit_right
      (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit (s * q))
  let φ : B →+* D := IsLocalization.Away.lift s hunit_s
  have hφq : IsUnit (φ qB) := by
    change IsUnit (φ (algebraMap A B q))
    rw [IsLocalization.Away.lift_eq]
    exact hunit_q
  let fwd : C →+* D := IsLocalization.Away.lift qB hφq
  let ψBase : A →+* C := (algebraMap B C).comp (algebraMap A B)
  have hunit_sq : IsUnit (ψBase (s * q)) := by
    rw [map_mul]
    exact ((IsLocalization.Away.algebraMap_isUnit s).map (algebraMap B C)).mul
      (IsLocalization.Away.algebraMap_isUnit qB)
  let bwd : D →+* C := IsLocalization.Away.lift (s * q) hunit_sq
  have hfwd_comp : ∀ x : A, fwd (algebraMap B C (algebraMap A B x)) = algebraMap A D x := by
    intro x
    rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
  have hbwd_comp : ∀ x : A, bwd (algebraMap A D x) = algebraMap B C (algebraMap A B x) := by
    intro x
    exact IsLocalization.Away.lift_eq (s * q) hunit_sq x
  have hleft : bwd.comp fwd = RingHom.id C := by
    apply IsLocalization.ringHom_ext (Submonoid.powers qB)
    apply IsLocalization.ringHom_ext (Submonoid.powers s)
    ext x
    simp only [RingHom.comp_apply, RingHom.id_apply, hfwd_comp, hbwd_comp]
  have hright : fwd.comp bwd = RingHom.id D := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (s * q))
    ext x
    simp only [RingHom.comp_apply, RingHom.id_apply, hbwd_comp, hfwd_comp]
  let e : C ≃+* D := RingEquiv.ofRingHom fwd bwd hright hleft
  have hreg' : IsRegSeq (e ∘ algebraMap B C ∘ algebraMap A B ∘ h) :=
    (hreg.localization (Submonoid.powers qB) (B := C)).of_equiv e
  convert hreg' using 1
  funext j
  exact (hfwd_comp (h j)).symm

/-- Existential local node chart on `U₀` with all spread-out regular-sequence, ideal,
separation, and Jacobian-unit properties. -/
theorem exists_nodeChart0 (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    let p := nodePt C 0 i m
    ∃ (g : Fin (r - 2) → MvPolynomial (Fin r) k) (a b s₀ : MvPolynomial (Fin r) k),
      MvPolynomial.eval p s₀ ≠ 0 ∧
      MvPolynomial.X (chart0Last (by omega : 1 ≤ r)) ∣ s₀ ∧
      compLin C 0 0 0 ∣ s₀ ∧
      compLin C i.succ 0 0 ∣ s₀ ∧
      (∀ (i' : Fin s) (m' : Fin (r + 2)), (i', m') ≠ (i, m) →
        MvPolynomial.eval (nodePt C 0 i' m') s₀ = 0) ∧
      (∀ β : Fin (s + 1), β ≠ 0 → β ≠ i.succ →
        Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away s₀))
          (compIdeal0 C β) = ⊤) ∧
      (∀ j, g j ∈ compIdeal0 C 0 ⊓ compIdeal0 C i.succ) ∧
      a ∈ compIdeal0 C 0 ∧
      b ∈ compIdeal0 C i.succ ∧
      (Matrix.of fun idx col : Fin r ↦
        MvPolynomial.pderiv col (nodeTuple hr g a b idx)).det ∣ s₀ ∧
      IsRegSeq (algebraMap (MvPolynomial (Fin r) k) (Localization.Away s₀) ∘
        nodeTuple hr g a b) ∧
      IsRegSeq (algebraMap (MvPolynomial (Fin r) k) (Localization.Away s₀) ∘
        nodeTuple hr g b a) ∧
      IsRegSeq (algebraMap (MvPolynomial (Fin r) k) (Localization.Away s₀) ∘
        nodeSeq hr g (a * b)) ∧
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away s₀)) (compIdeal0 C 0) =
        Ideal.span (Set.range (algebraMap (MvPolynomial (Fin r) k) (Localization.Away s₀) ∘
          nodeSeq hr g a)) ∧
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away s₀))
          (compIdeal0 C i.succ) =
        Ideal.span (Set.range (algebraMap (MvPolynomial (Fin r) k) (Localization.Away s₀) ∘
          nodeSeq hr g b)) ∧
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away s₀)) (combIdeal0 C) =
        Ideal.span (Set.range (algebraMap (MvPolynomial (Fin r) k) (Localization.Away s₀) ∘
          nodeSeq hr g (a * b))) ∧
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away s₀)) (mvMaxIdeal p) =
        Ideal.span (Set.range (algebraMap (MvPolynomial (Fin r) k) (Localization.Away s₀) ∘
          nodeTuple hr g a b)) := by
  classical
  let p := nodePt C 0 i m
  let P := MvPolynomial (Fin r) k
  obtain ⟨g, a, b, hg_mem, ha_mem, hb_mem, hdet, hreg_ab, hreg_ba, hreg_mul,
    hI0, hI1, hIinf, hmax⟩ :=
    exists_node_atPrime_regSeq hr C 0 i m (compF_ne_zero C 0) (compF_ne_zero C i.succ)
      (C.node_X0_ne_zero i m)
  obtain ⟨s1, hs1, hreg1⟩ := exists_away_isRegSeq_of_atPrime (mvMaxIdeal p) _ hreg_ab
  obtain ⟨s2, hs2, hreg2⟩ := exists_away_isRegSeq_of_atPrime (mvMaxIdeal p) _ hreg_ba
  obtain ⟨s3, hs3, hreg3⟩ := exists_away_isRegSeq_of_atPrime (mvMaxIdeal p) _ hreg_mul
  have hI0_ge : Ideal.span (Set.range (nodeSeq hr g a)) ≤ compIdeal0 C 0 := by
    rw [Ideal.span_le]; rintro _ ⟨idx, rfl⟩
    exact forall_nodeSeq hr (fun j ↦ (hg_mem j).1) ha_mem idx
  have hI1_ge : Ideal.span (Set.range (nodeSeq hr g b)) ≤ compIdeal0 C i.succ := by
    rw [Ideal.span_le]; rintro _ ⟨idx, rfl⟩
    exact forall_nodeSeq hr (fun j ↦ (hg_mem j).2) hb_mem idx
  have hInf_ge : Ideal.span (Set.range (nodeSeq hr g (a * b))) ≤
      compIdeal0 C 0 ⊓ compIdeal0 C i.succ := by
    rw [Ideal.span_le]; rintro _ ⟨idx, rfl⟩
    exact forall_nodeSeq hr hg_mem
      ⟨Ideal.mul_mem_right _ _ ha_mem, Ideal.mul_mem_left _ _ hb_mem⟩ idx
  have hmax_ge : Ideal.span (Set.range (nodeTuple hr g a b)) ≤ mvMaxIdeal p := by
    have h0_le : compIdeal0 C 0 ≤ mvMaxIdeal p :=
      evChartComp_ker_le_mvMaxIdeal C 0 0 (C.spinePt i m)
        (by simpa [compF_def] using compF_eval_spine_ne_zero C i m)
    have h1_le : compIdeal0 C i.succ ≤ mvMaxIdeal p := by
      rw [show p = compPt C i.succ 0 1 (C.toothPt i m) from nodePt_eq_tooth C 0 i m]
      exact evChartComp_ker_le_mvMaxIdeal C i.succ 0 (C.toothPt i m)
        (by simpa [compF_def] using compF_eval_tooth_ne_zero C i m)
    rw [Ideal.span_le]; rintro _ ⟨idx, rfl⟩
    exact forall_nodeTuple hr (fun j ↦ h0_le (hg_mem j).1) (h0_le ha_mem) (h1_le hb_mem) idx
  have hmap_span_seq : ∀ c : P,
      Ideal.map (algebraMap P (Localization.AtPrime (mvMaxIdeal p)))
        (Ideal.span (Set.range (nodeSeq hr g c))) =
      Ideal.span (Set.range (algebraMap P (Localization.AtPrime (mvMaxIdeal p)) ∘
        nodeSeq hr g c)) := fun c ↦ by rw [Ideal.map_span, Set.range_comp]
  have hmap_span_tup :
      Ideal.map (algebraMap P (Localization.AtPrime (mvMaxIdeal p)))
        (Ideal.span (Set.range (nodeTuple hr g a b))) =
      Ideal.span (Set.range (algebraMap P (Localization.AtPrime (mvMaxIdeal p)) ∘
        nodeTuple hr g a b)) := by rw [Ideal.map_span, Set.range_comp]
  obtain ⟨s4, hs4, heq4⟩ := exists_away_eq_of_atPrime hI0_ge (hI0.trans (hmap_span_seq a).symm)
  obtain ⟨s5, hs5, heq5⟩ := exists_away_eq_of_atPrime hI1_ge (hI1.trans (hmap_span_seq b).symm)
  obtain ⟨s6, hs6, heq6⟩ :=
    exists_away_eq_of_atPrime hInf_ge (hIinf.trans (hmap_span_seq (a * b)).symm)
  obtain ⟨s7, hs7, heq7⟩ := exists_away_eq_of_atPrime hmax_ge (hmax.trans hmap_span_tup.symm)
  have hsep_comp : ∀ β : Fin (s + 1), β ≠ 0 → β ≠ i.succ →
      ∃ q ∈ compIdeal0 C β, MvPolynomial.eval p q ≠ 0 := by
    intro β hβ0 hβi
    obtain ⟨j, hβj⟩ := Fin.exists_succ_eq.mpr hβ0
    subst hβj
    have hji : j ≠ i := fun h ↦ hβi (by rw [h])
    obtain ⟨aβ, bβ, hne⟩ := exists_minor2x2_eval_ne_zero (by omega : 1 ≤ r)
      (C.comp_det_ne_zero j.succ) 0 p (fun u v c huv hc heq ↦ by
        have hhom : (fun l : Fin (r + 1) ↦ MvPolynomial.eval p (homCoord r 0 l)) =
            ((C.comp 0).mulVec (veroneseHom r 1 (C.spinePt i m)) 0)⁻¹ •
              (C.comp 0).mulVec (veroneseHom r 1 (C.spinePt i m)) := by
          ext l
          change MvPolynomial.eval (affineVeronesePt (C.comp 0) 0 1 (C.spinePt i m))
            (homCoord r 0 l) = _
          rw [eval_homCoord_affineVeronesePt (C.comp 0) 0 1 (C.spinePt i m)
            (C.node_X0_ne_zero i m) l, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
        rw [hhom, smul_smul] at heq
        have hscale : c * ((C.comp 0).mulVec (veroneseHom r 1 (C.spinePt i m)) 0)⁻¹ ≠ 0 :=
          mul_ne_zero hc (inv_ne_zero (C.node_X0_ne_zero i m))
        obtain ⟨hγ, hw₁⟩ := nodeRatio_spec C i m
        have hdisj : (C.comp j.succ).mulVec (veroneseHom r u v) =
            (c * ((C.comp 0).mulVec (veroneseHom r 1 (C.spinePt i m)) 0)⁻¹ *
              (nodeRatio C i m)⁻¹) •
              (C.comp i.succ).mulVec (veroneseHom r 1 (C.toothPt i m)) := by
          rw [hw₁, smul_smul, mul_assoc, inv_mul_cancel₀ hγ, mul_one]; exact heq
        exact C.teeth_disjoint hji u v 1 (C.toothPt i m) _ huv (Or.inl one_ne_zero)
          (mul_ne_zero hscale (inv_ne_zero hγ)) hdisj)
    exact ⟨minor2x2 (C.comp j.succ) 0 aβ bβ,
      minor2x2_mem_compIdeal C j.succ 0 (compF_ne_zero C j.succ) aβ bβ, hne⟩
  let otherComps : Finset (Fin (s + 1)) := (Finset.univ.erase 0).erase i.succ
  have hsep_comp' : ∀ β ∈ otherComps, ∃ q ∈ compIdeal0 C β, MvPolynomial.eval p q ≠ 0 :=
    fun β hβ ↦ hsep_comp β (Finset.mem_erase.mp (Finset.mem_erase.mp hβ).2).1
      (Finset.mem_erase.mp hβ).1
  choose qComp hqComp_mem hqComp_ne using hsep_comp'
  let sComp : P := ∏ β ∈ otherComps.attach, qComp β.1 β.2
  have hsComp_ne : MvPolynomial.eval p sComp ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun β _ ↦ hqComp_ne β.1 β.2
  let otherNodes : Finset (Fin s × Fin (r + 2)) := Finset.univ.erase (i, m)
  have hsep_node : ∀ ν ∈ otherNodes, ∃ q : P,
      MvPolynomial.eval (nodePt C 0 ν.1 ν.2) q = 0 ∧ MvPolynomial.eval p q ≠ 0 := by
    intro ν hν
    have hne_pt : nodePt C 0 ν.1 ν.2 ≠ p :=
      fun h ↦ (Finset.mem_erase.mp hν).1 (nodePt_injective (by omega) C 0 C.node_X0_ne_zero h)
    obtain ⟨coord, hcoord⟩ := Function.ne_iff.mp hne_pt
    exact ⟨MvPolynomial.X coord - MvPolynomial.C (nodePt C 0 ν.1 ν.2 coord), by simp,
      by simp [sub_ne_zero, Ne.symm hcoord]⟩
  choose qNode hqNode_zero hqNode_ne using hsep_node
  let sNodes : P := ∏ ν ∈ otherNodes.attach, qNode ν.1 ν.2
  have hsNodes_ne : MvPolynomial.eval p sNodes ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun ν _ ↦ hqNode_ne ν.1 ν.2
  let jacDet : P := (Matrix.of fun idx col : Fin r ↦
    MvPolynomial.pderiv col (nodeTuple hr g a b idx)).det
  have hjacDet_ne : MvPolynomial.eval p jacDet ≠ 0 := by
    have hev : MvPolynomial.eval p jacDet =
        (Matrix.of fun idx col : Fin r ↦ diffAt p (nodeTuple hr g a b idx) col).det := by
      dsimp only [jacDet]
      rw [RingHom.map_det (MvPolynomial.eval p)]
      rfl
    rw [hev]; exact hdet
  have hXlast_ne : MvPolynomial.eval p (MvPolynomial.X (chart0Last (by omega : 1 ≤ r))) ≠ 0 := by
    rw [MvPolynomial.eval_X]
    have hlast_val : (chart0Last (by omega : 1 ≤ r)).val = r - 1 := rfl
    change (C.comp 0).mulVec (veroneseHom r 1 (C.spinePt i m))
        ((0 : Fin (r + 1)).succAbove (chart0Last (by omega : 1 ≤ r))) /
      (C.comp 0).mulVec (veroneseHom r 1 (C.spinePt i m)) 0 ≠ 0
    have hsucc : (0 : Fin (r + 1)).succAbove (chart0Last (by omega : 1 ≤ r)) = Fin.last r :=
      Fin.ext (by simp [Fin.succAbove, hlast_val]; omega)
    rw [hsucc]
    exact div_ne_zero (C.node_Xr_ne_zero i m) (C.node_X0_ne_zero i m)
  have hL0_ne : MvPolynomial.eval p (compLin C 0 0 0) ≠ 0 := by
    change MvPolynomial.eval (affineVeronesePt (C.comp 0) 0 1 (C.spinePt i m))
      (compLin C 0 0 0) ≠ 0
    rw [compLin_def, eval_linForm_affineVeronesePt (C.comp_det_ne_zero 0) 0 1 (C.spinePt i m)
      (C.node_X0_ne_zero i m) 0]
    simp [veroneseHom_apply, C.node_X0_ne_zero i m]
  have hL1_ne : MvPolynomial.eval p (compLin C i.succ 0 0) ≠ 0 := by
    obtain ⟨hγ, hw₁_eq⟩ := nodeRatio_spec C i m
    have hw₁ : (C.comp i.succ).mulVec (veroneseHom r 1 (C.toothPt i m)) 0 ≠ 0 := by
      rw [hw₁_eq, Pi.smul_apply, smul_eq_mul]; exact mul_ne_zero hγ (C.node_X0_ne_zero i m)
    rw [show p = compPt C i.succ 0 1 (C.toothPt i m) from nodePt_eq_tooth C 0 i m]
    change MvPolynomial.eval (affineVeronesePt (C.comp i.succ) 0 1 (C.toothPt i m))
      (compLin C i.succ 0 0) ≠ 0
    rw [compLin_def, eval_linForm_affineVeronesePt (C.comp_det_ne_zero i.succ) 0 1
        (C.toothPt i m) hw₁ 0]
    simp [veroneseHom_apply, hw₁]
  let s₀ : P :=
    s1 * s2 * s3 * s4 * s5 * s6 * s7 * sComp * sNodes * jacDet *
      MvPolynomial.X (chart0Last (by omega : 1 ≤ r)) * compLin C 0 0 0 * compLin C i.succ 0 0
  have dL : ∀ {x y z : P}, x ∣ y → x ∣ y * z := fun h ↦ dvd_mul_of_dvd_left h _
  have dR : ∀ (x y : P), y ∣ x * y := fun _ _ ↦ dvd_mul_left _ _
  have hdvd_s1 : s1 ∣ s₀ := dL (dL (dL (dL (dL (dL (dL (dL (dL (dL (dL (dvd_mul_right _ _)))))))))))
  have hdvd_s2 : s2 ∣ s₀ := dL (dL (dL (dL (dL (dL (dL (dL (dL (dL (dL (dR _ _)))))))))))
  have hdvd_s3 : s3 ∣ s₀ := dL (dL (dL (dL (dL (dL (dL (dL (dL (dL (dR _ _))))))))))
  have hdvd_s4 : s4 ∣ s₀ := dL (dL (dL (dL (dL (dL (dL (dL (dL (dR _ _)))))))))
  have hdvd_s5 : s5 ∣ s₀ := dL (dL (dL (dL (dL (dL (dL (dL (dR _ _))))))))
  have hdvd_s6 : s6 ∣ s₀ := dL (dL (dL (dL (dL (dL (dL (dR _ _)))))))
  have hdvd_s7 : s7 ∣ s₀ := dL (dL (dL (dL (dL (dL (dR _ _))))))
  have hdvd_sComp : sComp ∣ s₀ := dL (dL (dL (dL (dL (dR _ _)))))
  have hdvd_sNodes : sNodes ∣ s₀ := dL (dL (dL (dL (dR _ _))))
  have hdvd_jacDet : jacDet ∣ s₀ := dL (dL (dL (dR _ _)))
  have hdvd_xLast : MvPolynomial.X (chart0Last (by omega : 1 ≤ r)) ∣ s₀ := dL (dL (dR _ _))
  have hdvd_L0 : compLin C 0 0 0 ∣ s₀ := dL (dR _ _)
  have hdvd_L1 : compLin C i.succ 0 0 ∣ s₀ := dR _ _
  have hnmem : ∀ x : P, x ∉ mvMaxIdeal p → MvPolynomial.eval p x ≠ 0 :=
    fun x hx h0 ↦ hx ((mem_mvMaxIdeal_iff p x).mpr h0)
  have hs₀_ne : MvPolynomial.eval p s₀ ≠ 0 := by
    dsimp only [s₀]
    simp only [map_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (hnmem s1 hs1) (hnmem s2 hs2)) (hnmem s3 hs3)) (hnmem s4 hs4)) (hnmem s5 hs5))
        (hnmem s6 hs6)) (hnmem s7 hs7)) hsComp_ne) hsNodes_ne) hjacDet_ne) hXlast_ne) hL0_ne) hL1_ne
  have hs_other_node : ∀ (i' : Fin s) (m' : Fin (r + 2)), (i', m') ≠ (i, m) →
      MvPolynomial.eval (nodePt C 0 i' m') s₀ = 0 := by
    intro i' m' hne
    have hmem : (i', m') ∈ otherNodes := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    have hdvd : qNode (i', m') hmem ∣ s₀ := dvd_trans
      (Finset.dvd_prod_of_mem (fun x : {x // x ∈ otherNodes} ↦ qNode x.1 x.2)
        (Finset.mem_attach otherNodes ⟨(i', m'), hmem⟩)) hdvd_sNodes
    obtain ⟨q, hq⟩ := hdvd
    rw [hq, map_mul, hqNode_zero (i', m') hmem, zero_mul]
  have hs_other_top : ∀ β : Fin (s + 1), β ≠ 0 → β ≠ i.succ →
      Ideal.map (algebraMap P (Localization.Away s₀)) (compIdeal0 C β) = ⊤ := by
    intro β hβ0 hβi
    have hβ : β ∈ otherComps :=
      Finset.mem_erase.mpr ⟨hβi, Finset.mem_erase.mpr ⟨hβ0, Finset.mem_univ _⟩⟩
    have hdvd : qComp β hβ ∣ s₀ := dvd_trans
      (Finset.dvd_prod_of_mem (fun x : {x // x ∈ otherComps} ↦ qComp x.1 x.2)
        (Finset.mem_attach otherComps ⟨β, hβ⟩)) hdvd_sComp
    obtain ⟨q, hq⟩ := hdvd
    have hunit : IsUnit (algebraMap P (Localization.Away s₀) (qComp β hβ)) :=
      isUnit_of_mul_isUnit_left
        (by rw [← map_mul, ← hq]; exact IsLocalization.Away.algebraMap_isUnit s₀)
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ (hqComp_mem β hβ)) hunit
  have heq_I0 := map_eq_of_dvd hdvd_s4 heq4
  have heq_I1 := map_eq_of_dvd hdvd_s5 heq5
  have heq_Inf := map_eq_of_dvd hdvd_s6 heq6
  have heq_Max := map_eq_of_dvd hdvd_s7 heq7
  rw [Ideal.map_span, ← Set.range_comp] at heq_I0 heq_I1 heq_Inf heq_Max
  have heq_comb : Ideal.map (algebraMap P (Localization.Away s₀)) (combIdeal0 C) =
      Ideal.span (Set.range (algebraMap P (Localization.Away s₀) ∘ nodeSeq hr g (a * b))) := by
    rw [combIdeal0_eq_iInf, map_iInf_localization_away, ← heq_Inf, map_inf_localization_away]
    apply le_antisymm
    · exact le_inf (iInf_le _ 0) (iInf_le _ i.succ)
    · refine le_iInf fun β ↦ ?_
      by_cases hβ0 : β = 0
      · subst hβ0; exact inf_le_left
      · by_cases hβi : β = i.succ
        · subst hβi; exact inf_le_right
        · rw [hs_other_top β hβ0 hβi]; exact le_top
  refine ⟨g, a, b, s₀, hs₀_ne, hdvd_xLast, hdvd_L0, hdvd_L1, hs_other_node, hs_other_top,
    hg_mem, ha_mem, hb_mem, hdvd_jacDet,
    isRegSeq_away_of_dvd hdvd_s1 hreg1, isRegSeq_away_of_dvd hdvd_s2 hreg2,
    isRegSeq_away_of_dvd hdvd_s3 hreg3, heq_I0, heq_I1, heq_comb, heq_Max⟩
where
  map_inf_localization_away (s₀ : MvPolynomial (Fin r) k)
      (I J : Ideal (MvPolynomial (Fin r) k)) :
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away s₀)) (I ⊓ J) =
        Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away s₀)) I ⊓
          Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away s₀)) J := by
    have h := map_iInf_localization_away s₀ (fun b : Bool ↦ if b then I else J)
    simpa [iInf_bool_eq] using h

/-- Local regular-sequence generators `g` (length `r - 2`) at node `(i, m)` on `U₀`. -/
noncomputable def nodeG0 (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    Fin (r - 2) → MvPolynomial (Fin r) k :=
  (exists_nodeChart0 hr C i m).choose

/-- Spine-vanishing local generator `a` at node `(i, m)` on `U₀`. -/
noncomputable def nodeA0 (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    MvPolynomial (Fin r) k :=
  (exists_nodeChart0 hr C i m).choose_spec.choose

/-- Tooth-vanishing local generator `b` at node `(i, m)` on `U₀`. -/
noncomputable def nodeB0 (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    MvPolynomial (Fin r) k :=
  (exists_nodeChart0 hr C i m).choose_spec.choose_spec.choose

/-- Principal open denominator `sNode0` defining the node neighborhood on `U₀`. -/
noncomputable def sNode0 (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    MvPolynomial (Fin r) k :=
  (exists_nodeChart0 hr C i m).choose_spec.choose_spec.choose_spec.choose

/-- The `r - 1` regular-sequence generators `(g, a * b)` of `combIdeal0 C` on `D(sNode0)`. -/
noncomputable def nodeSeq0 (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    Fin (r - 1) → MvPolynomial (Fin r) k :=
  nodeSeq hr (nodeG0 hr C i m) (nodeA0 hr C i m * nodeB0 hr C i m)

/-- The `r`-tuple `(g, a, b)` generating `mvMaxIdeal (nodePt C 0 i m)` on `D(sNode0)`. -/
noncomputable def nodeTuple0 (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    Fin r → MvPolynomial (Fin r) k :=
  nodeTuple hr (nodeG0 hr C i m) (nodeA0 hr C i m) (nodeB0 hr C i m)

/-- Definitional unfolding of `nodeSeq0 hr C i m` as `nodeSeq hr g (a * b)`. -/
theorem nodeSeq0_def (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    nodeSeq0 hr C i m = nodeSeq hr (nodeG0 hr C i m) (nodeA0 hr C i m * nodeB0 hr C i m) :=
  rfl

/-- Definitional unfolding of `nodeTuple0 hr C i m` as `nodeTuple hr g a b`. -/
theorem nodeTuple0_def (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    nodeTuple0 hr C i m = nodeTuple hr (nodeG0 hr C i m) (nodeA0 hr C i m) (nodeB0 hr C i m) :=
  rfl

private abbrev nodeSpec0 (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :=
  (exists_nodeChart0 hr C i m).choose_spec.choose_spec.choose_spec.choose_spec

/-- The node chart denominator `sNode0 hr C i m` is nonzero at node `(i, m)`. -/
@[simp]
theorem sNode0_eval_ne_zero (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    MvPolynomial.eval (nodePt C 0 i m) (sNode0 hr C i m) ≠ 0 :=
  (nodeSpec0 hr C i m).1

/-- The overlap coordinate `X (chart0Last _)` divides `sNode0 hr C i m`. -/
theorem chart0Last_dvd_sNode0 (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    MvPolynomial.X (chart0Last (by omega : 1 ≤ r)) ∣ sNode0 hr C i m :=
  (nodeSpec0 hr C i m).2.1

/-- The spine linear form `compLin C 0 0 0` divides `sNode0 hr C i m`. -/
theorem compLin0_dvd_sNode0 (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    compLin C 0 0 0 ∣ sNode0 hr C i m :=
  (nodeSpec0 hr C i m).2.2.1

/-- The tooth linear form `compLin C i.succ 0 0` divides `sNode0 hr C i m`. -/
theorem compLinTooth_dvd_sNode0 (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) :
    compLin C i.succ 0 0 ∣ sNode0 hr C i m :=
  (nodeSpec0 hr C i m).2.2.2.1

/-- The denominator `sNode0 hr C i m` vanishes at every node `(i', m') ≠ (i, m)`. -/
theorem sNode0_eval_other_eq_zero (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) (i' : Fin s) (m' : Fin (r + 2)) (hne : (i', m') ≠ (i, m)) :
    MvPolynomial.eval (nodePt C 0 i' m') (sNode0 hr C i m) = 0 :=
  (nodeSpec0 hr C i m).2.2.2.2.1 i' m' hne

/-- Every component ideal `compIdeal0 C β` with `β ≠ 0, i.succ` becomes `⊤` on `D(sNode0)`. -/
theorem sNode0_other_compIdeal_eq_top (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) (β : Fin (s + 1)) (h0 : β ≠ 0) (hi : β ≠ i.succ) :
    Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m)))
      (compIdeal0 C β) = ⊤ :=
  (nodeSpec0 hr C i m).2.2.2.2.2.1 β h0 hi

/-- Each common local generator `nodeG0 hr C i m j` lies in both the spine and tooth ideals. -/
theorem nodeG0_mem (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2))
    (j : Fin (r - 2)) :
    nodeG0 hr C i m j ∈ compIdeal0 C 0 ⊓ compIdeal0 C i.succ :=
  (nodeSpec0 hr C i m).2.2.2.2.2.2.1 j

/-- The spine local generator `nodeA0 hr C i m` lies in `compIdeal0 C 0`. -/
theorem nodeA0_mem (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    nodeA0 hr C i m ∈ compIdeal0 C 0 :=
  (nodeSpec0 hr C i m).2.2.2.2.2.2.2.1

/-- The tooth local generator `nodeB0 hr C i m` lies in `compIdeal0 C i.succ`. -/
theorem nodeB0_mem (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    nodeB0 hr C i m ∈ compIdeal0 C i.succ :=
  (nodeSpec0 hr C i m).2.2.2.2.2.2.2.2.1

/-- The Jacobian determinant of `nodeTuple0 hr C i m` divides `sNode0 hr C i m`. -/
theorem nodeJacDet0_dvd_sNode0 (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) :
    (Matrix.of fun idx col : Fin r ↦
      MvPolynomial.pderiv col (nodeTuple0 hr C i m idx)).det ∣ sNode0 hr C i m :=
  (nodeSpec0 hr C i m).2.2.2.2.2.2.2.2.2.1

/-- The tuple `nodeTuple0 hr C i m = (g, a, b)` is a regular sequence on `D(sNode0)`. -/
theorem isRegSeq_nodeTuple0 (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    IsRegSeq (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m)) ∘
      nodeTuple0 hr C i m) :=
  (nodeSpec0 hr C i m).2.2.2.2.2.2.2.2.2.2.1

/-- The swapped tuple `(g, b, a)` is a regular sequence on `D(sNode0)`. -/
theorem isRegSeq_nodeTuple0_swap (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) :
    IsRegSeq (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m)) ∘
      nodeTuple hr (nodeG0 hr C i m) (nodeB0 hr C i m) (nodeA0 hr C i m)) :=
  (nodeSpec0 hr C i m).2.2.2.2.2.2.2.2.2.2.2.1

/-- The `r - 1`-tuple `nodeSeq0 hr C i m = (g, a * b)` is a regular sequence on `D(sNode0)`. -/
theorem isRegSeq_nodeSeq0 (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    IsRegSeq (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m)) ∘
      nodeSeq0 hr C i m) :=
  (nodeSpec0 hr C i m).2.2.2.2.2.2.2.2.2.2.2.2.1

/-- On `D(sNode0)`, the spine ideal `compIdeal0 C 0` is generated by `(g, a)`. -/
theorem map_compIdeal0_spine_sNode0 (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) :
    Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m)))
      (compIdeal0 C 0) =
      Ideal.span (Set.range (algebraMap (MvPolynomial (Fin r) k)
        (Localization.Away (sNode0 hr C i m)) ∘
        nodeSeq hr (nodeG0 hr C i m) (nodeA0 hr C i m))) :=
  (nodeSpec0 hr C i m).2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- On `D(sNode0)`, the tooth ideal `compIdeal0 C i.succ` is generated by `(g, b)`. -/
theorem map_compIdeal0_tooth_sNode0 (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) :
    Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m)))
      (compIdeal0 C i.succ) =
      Ideal.span (Set.range (algebraMap (MvPolynomial (Fin r) k)
        (Localization.Away (sNode0 hr C i m)) ∘
        nodeSeq hr (nodeG0 hr C i m) (nodeB0 hr C i m))) :=
  (nodeSpec0 hr C i m).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- On `D(sNode0)`, the comb ideal `combIdeal0 C` is generated by `nodeSeq0 hr C i m`. -/
theorem map_combIdeal0_sNode0 (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m)))
      (combIdeal0 C) =
      Ideal.span (Set.range (algebraMap (MvPolynomial (Fin r) k)
        (Localization.Away (sNode0 hr C i m)) ∘ nodeSeq0 hr C i m)) :=
  (nodeSpec0 hr C i m).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

/-- On `D(sNode0)`, the maximal ideal of node `(i, m)` is generated by `nodeTuple0 hr C i m`. -/
theorem map_mvMaxIdeal_sNode0 (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m)))
      (mvMaxIdeal (nodePt C 0 i m)) =
      Ideal.span (Set.range (algebraMap (MvPolynomial (Fin r) k)
        (Localization.Away (sNode0 hr C i m)) ∘ nodeTuple0 hr C i m)) :=
  (nodeSpec0 hr C i m).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- On `D(sNode0)`, the maximal ideal of node `(i, m)` equals the sum of the spine and tooth
component ideals. -/
theorem map_mvMaxIdeal_eq_sup_sNode0 (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) :
    Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m)))
      (mvMaxIdeal (nodePt C 0 i m)) =
    Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m)))
        (compIdeal0 C 0) ⊔
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m)))
        (compIdeal0 C i.succ) := by
  rw [map_mvMaxIdeal_sNode0, map_compIdeal0_spine_sNode0, map_compIdeal0_tooth_sNode0,
    nodeTuple0_def]
  let ι := algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m))
  change Ideal.span (Set.range (ι ∘ nodeTuple hr (nodeG0 hr C i m) (nodeA0 hr C i m)
      (nodeB0 hr C i m))) =
    Ideal.span (Set.range (ι ∘ nodeSeq hr (nodeG0 hr C i m) (nodeA0 hr C i m))) ⊔
      Ideal.span (Set.range (ι ∘ nodeSeq hr (nodeG0 hr C i m) (nodeB0 hr C i m)))
  rw [span_range_comp_nodeTuple, span_range_comp_nodeSeq, span_range_comp_nodeSeq]
  let G := Ideal.span (Set.range (ι ∘ nodeG0 hr C i m))
  let A := Ideal.span {ι (nodeA0 hr C i m)}
  let B := Ideal.span {ι (nodeB0 hr C i m)}
  change G ⊔ A ⊔ B = (G ⊔ A) ⊔ (G ⊔ B)
  rw [sup_left_comm (G ⊔ A) G B, ← sup_assoc G (G ⊔ A) B, ← sup_assoc G G A, sup_idem]

end NodeSpreading

end AlgebraicGeometry
