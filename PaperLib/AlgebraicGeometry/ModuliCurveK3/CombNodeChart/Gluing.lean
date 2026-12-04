module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombNodeChart.Spreading

/-!
# Glued Node Charts on Rational Combs

Transports each principal open node neighborhood `D(sNode0 hr C i m)` on chart `U₀ = {X₀ ≠ 0}` to a
matching principal open neighborhood `D(sNode1 hr C i m)` on chart `U₁ = {Xᵣ ≠ 0}` via the
`k`-algebra isomorphism `nodeGlueEquiv hr C i m` compatible with `chartGlueEquiv k hr`, carrying
over the component ideals, comb ideal, node maximal ideal, and regular-sequence presentations.

## Main declarations

* `AlgebraicGeometry.exists_chartGlueAwayEquiv`: principal-open chart gluing isomorphism extending
  `chartGlueEquiv k hr`.
* `AlgebraicGeometry.sNode1`, `AlgebraicGeometry.nodeGlueEquiv`: glued node denominator on `U₁`
  and the gluing isomorphism `Localization.Away (sNode0 ...) ≃ₐ[k] Localization.Away (sNode1 ...)`.
* `AlgebraicGeometry.nodeGlueEquiv_compat`, `AlgebraicGeometry.map_compIdeal0_nodeGlueEquiv`,
  `AlgebraicGeometry.map_combIdeal0_nodeGlueEquiv`,
  `AlgebraicGeometry.map_mvMaxIdeal_nodeGlueEquiv`: compatibility of `nodeGlueEquiv` with
  `chartGlueEquiv`, component ideals, comb ideals, and node maximal ideals.
* `AlgebraicGeometry.sNode1_eval_ne_zero`, `AlgebraicGeometry.map_mvMaxIdeal_eq_sup_sNode1`,
  `AlgebraicGeometry.sNode1_other_compIdeal_eq_top`, `AlgebraicGeometry.map_combIdeal1_sNode1`,
  `AlgebraicGeometry.isRegSeq_nodeSeq1`: transported node chart specifications on `U₁`.
-/

@[expose] public section

open scoped BigOperators Polynomial Matrix

namespace AlgebraicGeometry

section NodeGluing

open PaperLib.AlgebraicGeometry (nodePt)

variable {k : Type*} [Field k] {r s : ℕ}

/-- Given `s : MvPolynomial (Fin r) k` divisible by `X (chart0Last hr)`, constructs a matching
denominator `s'` on `U₁` divisible by `X (chart1Zero hr)` together with a `k`-algebra isomorphism
`Localization.Away s ≃ₐ[k] Localization.Away s'` compatible with `chartGlueEquiv k hr`. -/
theorem exists_chartGlueAwayEquiv (hr : 1 ≤ r) (s : MvPolynomial (Fin r) k)
    (hs : MvPolynomial.X (chart0Last hr) ∣ s) :
    let P := MvPolynomial (Fin r) k
    let L0 := Localization.Away (MvPolynomial.X (chart0Last hr) : P)
    let L1 := Localization.Away (MvPolynomial.X (chart1Zero hr) : P)
    ∃ (s' : P) (e : Localization.Away s ≃ₐ[k] Localization.Away s'),
      MvPolynomial.X (chart1Zero hr) ∣ s' ∧
      ∀ (f : P),
        ∃ (h0 : IsUnit (algebraMap P (Localization.Away s) (MvPolynomial.X (chart0Last hr))))
          (h1 : IsUnit (algebraMap P (Localization.Away s') (MvPolynomial.X (chart1Zero hr)))),
          e (IsLocalization.Away.liftAlgHom (S := L0)
              (f := IsScalarTower.toAlgHom k P (Localization.Away s))
              (MvPolynomial.X (chart0Last hr)) h0 (algebraMap P L0 f)) =
            IsLocalization.Away.liftAlgHom (S := L1)
              (f := IsScalarTower.toAlgHom k P (Localization.Away s'))
              (MvPolynomial.X (chart1Zero hr)) h1
              (chartGlueEquiv k hr (algebraMap P L0 f)) := by
  let P := MvPolynomial (Fin r) k
  let xLast : P := MvPolynomial.X (chart0Last hr)
  let yZero : P := MvPolynomial.X (chart1Zero hr)
  let L0 := Localization.Away xLast
  let L1 := Localization.Away yZero
  let eG : L0 ≃ₐ[k] L1 := chartGlueEquiv k hr
  obtain ⟨⟨num, _, d, rfl⟩, hnum⟩ :=
    IsLocalization.surj (Submonoid.powers yZero) (eG (algebraMap P L0 s))
  dsimp only at hnum
  let s' : P := yZero * num
  have hunit_yZero : IsUnit (algebraMap P (Localization.Away s') yZero) :=
    isUnit_of_mul_isUnit_left (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit s')
  have hunit_num : IsUnit (algebraMap P (Localization.Away s') num) :=
    isUnit_of_mul_isUnit_right (by rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit s')
  have hunit_xLast : IsUnit (algebraMap P (Localization.Away s) xLast) := by
    obtain ⟨q, hq⟩ := hs
    exact isUnit_of_mul_isUnit_left
      (by rw [← map_mul, ← hq]; exact IsLocalization.Away.algebraMap_isUnit s)
  let ι0 : L0 →ₐ[k] Localization.Away s :=
    IsLocalization.Away.liftAlgHom (S := L0)
      (f := IsScalarTower.toAlgHom k P (Localization.Away s)) xLast hunit_xLast
  let ι1 : L1 →ₐ[k] Localization.Away s' :=
    IsLocalization.Away.liftAlgHom (S := L1)
      (f := IsScalarTower.toAlgHom k P (Localization.Away s')) yZero hunit_yZero
  have hι0_eq : ∀ f : P, ι0 (algebraMap P L0 f) = algebraMap P (Localization.Away s) f := fun f ↦
    (IsLocalization.Away.liftAlgHom_apply ..).trans (IsLocalization.Away.lift_eq _ _ f)
  have hι1_eq : ∀ f : P, ι1 (algebraMap P L1 f) = algebraMap P (Localization.Away s') f := fun f ↦
    (IsLocalization.Away.liftAlgHom_apply ..).trans (IsLocalization.Away.lift_eq _ _ f)
  let fwdBase : P →ₐ[k] Localization.Away s' :=
    (ι1.comp eG.toAlgHom).comp (IsScalarTower.toAlgHom k P L0)
  have hfwd_s_unit : IsUnit (fwdBase s) := by
    have hm : fwdBase s * algebraMap P (Localization.Away s') (yZero ^ d) =
        algebraMap P (Localization.Away s') num := by
      rw [← hι1_eq (yZero ^ d), ← hι1_eq num]
      change ι1 (eG (algebraMap P L0 s)) * ι1 (algebraMap P L1 (yZero ^ d)) =
        ι1 (algebraMap P L1 num)
      rw [← map_mul, hnum]
    exact isUnit_of_mul_isUnit_left (hm.symm ▸ hunit_num)
  let fwd : Localization.Away s →ₐ[k] Localization.Away s' :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away s) (f := fwdBase) s hfwd_s_unit
  let bwdBase : P →ₐ[k] Localization.Away s :=
    (ι0.comp eG.symm.toAlgHom).comp (IsScalarTower.toAlgHom k P L1)
  have hbwd_yZero_unit : IsUnit (bwdBase yZero) :=
    ((IsLocalization.Away.algebraMap_isUnit yZero).map eG.symm.toAlgHom.toRingHom).map ι0.toRingHom
  have hbwd_s'_unit : IsUnit (bwdBase s') := by
    have hnum_eq : bwdBase num = algebraMap P (Localization.Away s) s * bwdBase yZero ^ d := by
      change ι0 (eG.symm (algebraMap P L1 num)) = _
      rw [← hnum, map_mul, eG.symm_apply_apply, map_mul, hι0_eq, map_pow, map_pow, map_pow]; rfl
    rw [show s' = yZero * num from rfl, map_mul, hnum_eq]
    exact hbwd_yZero_unit.mul
      ((IsLocalization.Away.algebraMap_isUnit s).mul (hbwd_yZero_unit.pow d))
  let bwd : Localization.Away s' →ₐ[k] Localization.Away s :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away s') (f := bwdBase) s' hbwd_s'_unit
  have hfwd_eq : ∀ f : P, fwd (algebraMap P (Localization.Away s) f) =
      ι1 (eG (algebraMap P L0 f)) := fun f ↦
    (IsLocalization.Away.liftAlgHom_apply ..).trans (IsLocalization.Away.lift_eq s hfwd_s_unit f)
  have hbwd_eq : ∀ f : P, bwd (algebraMap P (Localization.Away s') f) =
      ι0 (eG.symm (algebraMap P L1 f)) := fun f ↦
    (IsLocalization.Away.liftAlgHom_apply ..).trans (IsLocalization.Away.lift_eq s' hbwd_s'_unit f)
  have hfwd_comp_ι0 : ∀ z : L0, fwd (ι0 z) = ι1 (eG z) := by
    have h : fwd.toRingHom.comp ι0.toRingHom = ι1.toRingHom.comp eG.toAlgHom.toRingHom :=
      IsLocalization.ringHom_ext (Submonoid.powers xLast) (RingHom.ext fun f ↦ by
        change fwd (ι0 (algebraMap P L0 f)) = ι1 (eG (algebraMap P L0 f))
        rw [hι0_eq f, hfwd_eq f])
    exact RingHom.congr_fun h
  have hbwd_comp_ι1 : ∀ z : L1, bwd (ι1 z) = ι0 (eG.symm z) := by
    have h : bwd.toRingHom.comp ι1.toRingHom = ι0.toRingHom.comp eG.symm.toAlgHom.toRingHom :=
      IsLocalization.ringHom_ext (Submonoid.powers yZero) (RingHom.ext fun f ↦ by
        change bwd (ι1 (algebraMap P L1 f)) = ι0 (eG.symm (algebraMap P L1 f))
        rw [hι1_eq f, hbwd_eq f])
    exact RingHom.congr_fun h
  let e : Localization.Away s ≃ₐ[k] Localization.Away s' :=
    AlgEquiv.ofAlgHom fwd bwd
      (AlgHom.toRingHom_injective (IsLocalization.ringHom_ext (Submonoid.powers s')
        (RingHom.ext fun f ↦ by
          change fwd (bwd (algebraMap P (Localization.Away s') f)) =
            algebraMap P (Localization.Away s') f
          rw [hbwd_eq f, hfwd_comp_ι0, eG.apply_symm_apply, hι1_eq f])))
      (AlgHom.toRingHom_injective (IsLocalization.ringHom_ext (Submonoid.powers s)
        (RingHom.ext fun f ↦ by
          change bwd (fwd (algebraMap P (Localization.Away s) f)) =
            algebraMap P (Localization.Away s) f
          rw [hfwd_eq f, hbwd_comp_ι1, eG.symm_apply_apply, hι0_eq f])))
  refine ⟨s', e, ⟨num, rfl⟩, fun f ↦ ⟨hunit_xLast, hunit_yZero, ?_⟩⟩
  exact hfwd_comp_ι0 (algebraMap P L0 f)

/-- Principal open denominator `sNode1` on `U₁` glued to `sNode0` via `chartGlueEquiv`. -/
noncomputable def sNode1 (hr : 2 ≤ r) (C : RationalComb k r s) (i : Fin s) (m : Fin (r + 2)) :
    MvPolynomial (Fin r) k :=
  (exists_chartGlueAwayEquiv (by omega : 1 ≤ r) (sNode0 hr C i m)
    (chart0Last_dvd_sNode0 hr C i m)).choose

/-- Gluing `k`-algebra isomorphism `Localization.Away (sNode0 hr C i m) ≃ₐ[k]
Localization.Away (sNode1 hr C i m)` compatible with `chartGlueEquiv k hr`. -/
noncomputable def nodeGlueEquiv (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) :
    Localization.Away (sNode0 hr C i m) ≃ₐ[k] Localization.Away (sNode1 hr C i m) :=
  (exists_chartGlueAwayEquiv (by omega : 1 ≤ r) (sNode0 hr C i m)
    (chart0Last_dvd_sNode0 hr C i m)).choose_spec.choose

/-- The overlap coordinate `X (chart1Zero _)` divides `sNode1 hr C i m`. -/
theorem chart1Zero_dvd_sNode1 (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) :
    MvPolynomial.X (chart1Zero (by omega : 1 ≤ r)) ∣ sNode1 hr C i m :=
  (exists_chartGlueAwayEquiv (by omega : 1 ≤ r) (sNode0 hr C i m)
    (chart0Last_dvd_sNode0 hr C i m)).choose_spec.choose_spec.1

/-- `nodeGlueEquiv hr C i m` commutes with `chartGlueEquiv` via the overlap localizations. -/
theorem nodeGlueEquiv_compat (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) :
    let P := MvPolynomial (Fin r) k
    let xLast : P := MvPolynomial.X (chart0Last (by omega : 1 ≤ r))
    let yZero : P := MvPolynomial.X (chart1Zero (by omega : 1 ≤ r))
    let L0 := Localization.Away xLast
    let L1 := Localization.Away yZero
    ∃ (h0 : IsUnit (algebraMap P (Localization.Away (sNode0 hr C i m)) xLast))
      (h1 : IsUnit (algebraMap P (Localization.Away (sNode1 hr C i m)) yZero)),
      (nodeGlueEquiv hr C i m).toAlgHom.comp
          (IsLocalization.Away.liftAlgHom (S := L0)
            (f := IsScalarTower.toAlgHom k P (Localization.Away (sNode0 hr C i m))) xLast h0) =
        (IsLocalization.Away.liftAlgHom (S := L1)
          (f := IsScalarTower.toAlgHom k P (Localization.Away (sNode1 hr C i m))) yZero h1).comp
          (chartGlueEquiv k (by omega : 1 ≤ r)).toAlgHom := by
  let P := MvPolynomial (Fin r) k
  let xLast : P := MvPolynomial.X (chart0Last (by omega : 1 ≤ r))
  have hcompat := (exists_chartGlueAwayEquiv (by omega : 1 ≤ r) (sNode0 hr C i m)
    (chart0Last_dvd_sNode0 hr C i m)).choose_spec.choose_spec.2
  obtain ⟨h0, h1, _⟩ := hcompat 0
  refine ⟨h0, h1, AlgHom.toRingHom_injective (IsLocalization.ringHom_ext (Submonoid.powers xLast)
    (RingHom.ext fun f ↦ (hcompat f).2.2))⟩

/-- `nodeGlueEquiv hr C i m` maps each localized component ideal `compIdeal0 C α` to
`compIdeal1 C α`. -/
theorem map_compIdeal0_nodeGlueEquiv (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) (α : Fin (s + 1)) :
    Ideal.map (nodeGlueEquiv hr C i m).toRingHom
      (Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m)))
        (compIdeal0 C α)) =
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode1 hr C i m)))
        (compIdeal1 C α) := by
  let P := MvPolynomial (Fin r) k
  let hr1 : 1 ≤ r := by omega
  let xLast : P := MvPolynomial.X (chart0Last hr1)
  let yZero : P := MvPolynomial.X (chart1Zero hr1)
  obtain ⟨h0, h1, hsq⟩ := nodeGlueEquiv_compat hr C i m
  let ι0 : Localization.Away xLast →ₐ[k] Localization.Away (sNode0 hr C i m) :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away xLast)
      (f := IsScalarTower.toAlgHom k P (Localization.Away (sNode0 hr C i m))) xLast h0
  let ι1 : Localization.Away yZero →ₐ[k] Localization.Away (sNode1 hr C i m) :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away yZero)
      (f := IsScalarTower.toAlgHom k P (Localization.Away (sNode1 hr C i m))) yZero h1
  have hι0_alg : ι0.toRingHom.comp (algebraMap P (Localization.Away xLast)) =
      algebraMap P (Localization.Away (sNode0 hr C i m)) :=
    RingHom.ext fun f ↦
      (IsLocalization.Away.liftAlgHom_apply ..).trans (IsLocalization.Away.lift_eq xLast h0 f)
  have hι1_alg : ι1.toRingHom.comp (algebraMap P (Localization.Away yZero)) =
      algebraMap P (Localization.Away (sNode1 hr C i m)) :=
    RingHom.ext fun f ↦
      (IsLocalization.Away.liftAlgHom_apply ..).trans (IsLocalization.Away.lift_eq yZero h1 f)
  have hsq_r : (nodeGlueEquiv hr C i m).toRingHom.comp ι0.toRingHom =
      ι1.toRingHom.comp (chartGlueEquiv k hr1).toRingHom := congrArg AlgHom.toRingHom hsq
  calc Ideal.map (nodeGlueEquiv hr C i m).toRingHom
        (Ideal.map (algebraMap P (Localization.Away (sNode0 hr C i m))) (compIdeal0 C α))
      = Ideal.map ((nodeGlueEquiv hr C i m).toRingHom.comp ι0.toRingHom)
          (Ideal.map (algebraMap P (Localization.Away xLast)) (compIdeal0 C α)) := by
        rw [← hι0_alg, ← Ideal.map_map, Ideal.map_map]
    _ = Ideal.map ι1.toRingHom (Ideal.map (chartGlueEquiv k hr1).toRingHom
          (Ideal.map (algebraMap P (Localization.Away xLast)) (compIdeal0 C α))) := by
        rw [hsq_r, ← Ideal.map_map]
    _ = Ideal.map ι1.toRingHom
          (Ideal.map (algebraMap P (Localization.Away yZero)) (compIdeal1 C α)) := by
        rw [map_compIdeal0_chartGlueEquiv hr1 C α]
    _ = Ideal.map (algebraMap P (Localization.Away (sNode1 hr C i m))) (compIdeal1 C α) := by
        rw [Ideal.map_map, hι1_alg]

/-- `nodeGlueEquiv hr C i m` maps the localized comb ideal `combIdeal0 C` to `combIdeal1 C`. -/
theorem map_combIdeal0_nodeGlueEquiv (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) :
    Ideal.map (nodeGlueEquiv hr C i m).toRingHom
      (Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m)))
        (combIdeal0 C)) =
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode1 hr C i m)))
        (combIdeal1 C) := by
  rw [combIdeal0_eq_iInf, combIdeal1_eq_iInf, map_iInf_localization_away,
    map_iInf_localization_away]
  have heq : Ideal.map (nodeGlueEquiv hr C i m).toRingHom
      (⨅ α : Fin (s + 1), Ideal.map (algebraMap _ (Localization.Away (sNode0 hr C i m)))
        (compIdeal0 C α)) =
      ⨅ α : Fin (s + 1), Ideal.map (nodeGlueEquiv hr C i m).toRingHom
        (Ideal.map (algebraMap _ (Localization.Away (sNode0 hr C i m))) (compIdeal0 C α)) := by
    apply le_antisymm (le_iInf fun α ↦ Ideal.map_mono (iInf_le _ α))
    intro y hy
    rw [Ideal.mem_map_iff_of_surjective (nodeGlueEquiv hr C i m).toRingHom
      (nodeGlueEquiv hr C i m).surjective]
    refine ⟨(nodeGlueEquiv hr C i m).symm y, Ideal.mem_iInf.mpr fun α ↦ ?_,
      AlgEquiv.apply_symm_apply _ y⟩
    have hα := Ideal.mem_iInf.mp hy α
    rw [Ideal.mem_map_iff_of_surjective (nodeGlueEquiv hr C i m).toRingHom
      (nodeGlueEquiv hr C i m).surjective] at hα
    obtain ⟨x, hx, rfl⟩ := hα
    change (nodeGlueEquiv hr C i m).symm ((nodeGlueEquiv hr C i m) x) ∈ _
    rwa [AlgEquiv.symm_apply_apply]
  rw [heq]
  exact iInf_congr fun α ↦ map_compIdeal0_nodeGlueEquiv hr C i m α

private theorem eval_nodePt0_comp_nodeGlueEquiv_symm (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) :
    let P := MvPolynomial (Fin r) k
    let ev0 : Localization.Away (sNode0 hr C i m) →+* k :=
      IsLocalization.Away.lift (sNode0 hr C i m)
        (isUnit_iff_ne_zero.mpr (sNode0_eval_ne_zero hr C i m))
    (ev0.comp (nodeGlueEquiv hr C i m).symm.toRingHom).comp
        (algebraMap P (Localization.Away (sNode1 hr C i m))) =
      MvPolynomial.eval (nodePt C (Fin.last r) i m) := by
  let P := MvPolynomial (Fin r) k
  let hr1 : 1 ≤ r := by omega
  let xLast : P := MvPolynomial.X (chart0Last hr1)
  let yZero : P := MvPolynomial.X (chart1Zero hr1)
  obtain ⟨h0u, h1u, hsq⟩ := nodeGlueEquiv_compat hr C i m
  let ι0 : Localization.Away xLast →ₐ[k] Localization.Away (sNode0 hr C i m) :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away xLast)
      (f := IsScalarTower.toAlgHom k P (Localization.Away (sNode0 hr C i m))) xLast h0u
  let ι1 : Localization.Away yZero →ₐ[k] Localization.Away (sNode1 hr C i m) :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away yZero)
      (f := IsScalarTower.toAlgHom k P (Localization.Away (sNode1 hr C i m))) yZero h1u
  let ev0 : Localization.Away (sNode0 hr C i m) →+* k :=
    IsLocalization.Away.lift (sNode0 hr C i m)
      (isUnit_iff_ne_zero.mpr (sNode0_eval_ne_zero hr C i m))
  let ψ : P →+* k :=
    (ev0.comp (nodeGlueEquiv hr C i m).symm.toRingHom).comp
      (algebraMap P (Localization.Away (sNode1 hr C i m)))
  have hψ_ι1 : ∀ z : Localization.Away yZero, ev0 ((nodeGlueEquiv hr C i m).symm (ι1 z)) =
      ev0 (ι0 ((chartGlueEquiv k hr1).symm z)) := fun z ↦ by
    congr 1; apply (nodeGlueEquiv hr C i m).injective
    rw [AlgEquiv.apply_symm_apply]
    have := AlgHom.congr_fun hsq ((chartGlueEquiv k hr1).symm z)
    simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] using this.symm
  have hι1_eq : ∀ p : P, ι1 (algebraMap P (Localization.Away yZero) p) =
      algebraMap P (Localization.Away (sNode1 hr C i m)) p := fun p ↦
    (IsLocalization.Away.liftAlgHom_apply ..).trans (IsLocalization.Away.lift_eq yZero h1u p)
  have hι0_eq : ∀ p : P, ι0 (algebraMap P (Localization.Away xLast) p) =
      algebraMap P (Localization.Away (sNode0 hr C i m)) p := fun p ↦
    (IsLocalization.Away.liftAlgHom_apply ..).trans (IsLocalization.Away.lift_eq xLast h0u p)
  have hev0_eq : ∀ p : P, ev0 (algebraMap P (Localization.Away (sNode0 hr C i m)) p) =
      MvPolynomial.eval (nodePt C 0 i m) p := fun p ↦
    IsLocalization.Away.lift_eq (sNode0 hr C i m)
      (isUnit_iff_ne_zero.mpr (sNode0_eval_ne_zero hr C i m)) p
  have hι1_ev : ∀ p : P,
      ev0 ((nodeGlueEquiv hr C i m).symm (ι1 (algebraMap P (Localization.Away yZero) p))) = ψ p :=
    fun p ↦ by rw [hι1_eq p]; rfl
  have hι0_ev : ∀ p : P,
      ev0 ((nodeGlueEquiv hr C i m).symm
        (ι1 (chartGlueEquiv k hr1 (algebraMap P (Localization.Away xLast) p)))) =
        MvPolynomial.eval (nodePt C 0 i m) p := fun p ↦ by
    rw [hψ_ι1, AlgEquiv.symm_apply_apply, hι0_eq p, hev0_eq p]
  have hw0 := C.node_X0_ne_zero i m
  have hwr := C.node_Xr_ne_zero i m
  have hψ_C : ∀ c : k, ψ (MvPolynomial.C c) = c := fun c ↦ by
    change ev0 ((nodeGlueEquiv hr C i m).symm
      (algebraMap k (Localization.Away (sNode1 hr C i m)) c)) = c
    rw [AlgEquiv.commutes]
    exact hev0_eq (MvPolynomial.C c) |>.trans (MvPolynomial.eval_C c)
  have hψ_y0 : ψ yZero = nodePt C (Fin.last r) i m (chart1Zero hr1) := by
    have hXlast := chartGlueEquiv_X k hr1 (chart0Last hr1)
    have hnot : ¬ ((chart0Last hr1).val + 1 < r) := by change ¬ ((r - 1) + 1 < r); omega
    simp only [hnot, ↓reduceDIte] at hXlast
    have hmul : algebraMap P (Localization.Away yZero) yZero *
        chartGlueEquiv k hr1 (algebraMap P (Localization.Away xLast) xLast) = 1 := by
      rw [hXlast]; exact IsLocalization.Away.mul_invSelf yZero
    have hmul' := congrArg (fun z ↦ ev0 ((nodeGlueEquiv hr C i m).symm (ι1 z))) hmul
    rw [map_mul, map_mul, map_mul, map_one, map_one, map_one, hι1_ev, hι0_ev,
      MvPolynomial.eval_X] at hmul'
    have hpt0 : nodePt C 0 i m (chart0Last hr1) =
        (C.comp 0).mulVec (veroneseHom r 1 (C.spinePt i m)) (Fin.last r) /
          (C.comp 0).mulVec (veroneseHom r 1 (C.spinePt i m)) 0 := by
      change (C.comp 0).mulVec (veroneseHom r 1 (C.spinePt i m))
          ((0 : Fin (r + 1)).succAbove (chart0Last hr1)) / _ = _
      congr 2; exact Fin.ext (by rw [Fin.succAbove_zero]; change (r - 1) + 1 = r; omega)
    have hpt1 : nodePt C (Fin.last r) i m (chart1Zero hr1) =
        (C.comp 0).mulVec (veroneseHom r 1 (C.spinePt i m)) 0 /
          (C.comp 0).mulVec (veroneseHom r 1 (C.spinePt i m)) (Fin.last r) := by
      change (C.comp 0).mulVec (veroneseHom r 1 (C.spinePt i m))
          ((Fin.last r).succAbove (chart1Zero hr1)) / _ = _
      congr 2; exact Fin.ext (by rw [Fin.succAbove_last]; rfl)
    rw [hpt0] at hmul'; rw [hpt1]
    field_simp [hw0, hwr] at hmul' ⊢; linear_combination hmul'
  apply MvPolynomial.ringHom_ext
  · intro c; rw [hψ_C, MvPolynomial.eval_C]
  · intro j
    by_cases hj0 : j.val = 0
    · rw [show j = chart1Zero hr1 from Fin.ext hj0, MvPolynomial.eval_X]; exact hψ_y0
    · let a : Fin r := ⟨j.val - 1, by omega⟩
      have ha_lt : a.val + 1 < r := by dsimp [a]; omega
      have hXa := chartGlueEquiv_X k hr1 a
      simp only [ha_lt, ↓reduceDIte] at hXa
      rw [show (⟨a.val + 1, ha_lt⟩ : Fin r) = j from Fin.ext (by dsimp [a]; omega)] at hXa
      have hmul : chartGlueEquiv k hr1 (algebraMap P (Localization.Away xLast) (MvPolynomial.X a)) *
          algebraMap P (Localization.Away yZero) yZero =
            algebraMap P (Localization.Away yZero) (MvPolynomial.X j) := by
        rw [hXa, mul_assoc, mul_comm (IsLocalization.Away.invSelf yZero),
          IsLocalization.Away.mul_invSelf, mul_one]
      have hmul' := congrArg (fun z ↦ ev0 ((nodeGlueEquiv hr C i m).symm (ι1 z))) hmul
      rw [map_mul, map_mul, map_mul, hι0_ev, MvPolynomial.eval_X, hι1_ev, hι1_ev, hψ_y0] at hmul'
      rw [MvPolynomial.eval_X, ← hmul']
      let w := (C.comp 0).mulVec (veroneseHom r 1 (C.spinePt i m))
      change w ((0 : Fin (r + 1)).succAbove a) / w 0 *
          (w ((Fin.last r).succAbove (chart1Zero hr1)) / w (Fin.last r)) =
        w ((Fin.last r).succAbove j) / w (Fin.last r)
      have ha_eq : (0 : Fin (r + 1)).succAbove a = (Fin.last r).succAbove j := by
        apply Fin.ext
        rw [Fin.succAbove_zero, Fin.succAbove_last]
        exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)
      have hz_eq : (Fin.last r).succAbove (chart1Zero hr1) = (0 : Fin (r + 1)) :=
        Fin.ext (by rw [Fin.succAbove_last]; rfl)
      rw [ha_eq, hz_eq, div_mul_div_comm, mul_comm (w 0) (w (Fin.last r))]
      exact mul_div_mul_right _ _ hw0

/-- The glued denominator `sNode1 hr C i m` is nonzero at node `(i, m)` on `U₁`. -/
theorem sNode1_eval_ne_zero (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) :
    MvPolynomial.eval (nodePt C (Fin.last r) i m) (sNode1 hr C i m) ≠ 0 := by
  let ev0 : Localization.Away (sNode0 hr C i m) →+* k :=
    IsLocalization.Away.lift (sNode0 hr C i m)
      (isUnit_iff_ne_zero.mpr (sNode0_eval_ne_zero hr C i m))
  have hunit : IsUnit (((ev0.comp (nodeGlueEquiv hr C i m).symm.toRingHom).comp
      (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode1 hr C i m))))
      (sNode1 hr C i m)) :=
    (IsLocalization.Away.algebraMap_isUnit (sNode1 hr C i m)).map
      (ev0.comp (nodeGlueEquiv hr C i m).symm.toRingHom)
  rw [eval_nodePt0_comp_nodeGlueEquiv_symm hr C i m] at hunit
  exact isUnit_iff_ne_zero.mp hunit

/-- `nodeGlueEquiv hr C i m` maps the localized maximal ideal of `nodePt C 0 i m` to that of
`nodePt C (Fin.last r) i m`. -/
theorem map_mvMaxIdeal_nodeGlueEquiv (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) :
    Ideal.map (nodeGlueEquiv hr C i m).toRingHom
      (Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m)))
        (mvMaxIdeal (nodePt C 0 i m))) =
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode1 hr C i m)))
        (mvMaxIdeal (nodePt C (Fin.last r) i m)) := by
  let P := MvPolynomial (Fin r) k
  let ev0 : Localization.Away (sNode0 hr C i m) →+* k :=
    IsLocalization.Away.lift (sNode0 hr C i m)
      (isUnit_iff_ne_zero.mpr (sNode0_eval_ne_zero hr C i m))
  let ev1 : Localization.Away (sNode1 hr C i m) →+* k :=
    IsLocalization.Away.lift (sNode1 hr C i m)
      (isUnit_iff_ne_zero.mpr (sNode1_eval_ne_zero hr C i m))
  have hev_symm : ev0.comp (nodeGlueEquiv hr C i m).symm.toRingHom = ev1 :=
    IsLocalization.ringHom_ext (Submonoid.powers (sNode1 hr C i m)) (RingHom.ext fun f ↦ by
      have hψ := RingHom.congr_fun (eval_nodePt0_comp_nodeGlueEquiv_symm hr C i m) f
      change ev0 ((nodeGlueEquiv hr C i m).symm (algebraMap P _ f)) = ev1 (algebraMap P _ f)
      rw [IsLocalization.Away.lift_eq (sNode1 hr C i m)
        (isUnit_iff_ne_zero.mpr (sNode1_eval_ne_zero hr C i m)) f]
      exact hψ)
  have hev_eq : ev1.comp (nodeGlueEquiv hr C i m).toRingHom = ev0 := RingHom.ext fun x ↦ by
    have := RingHom.congr_fun hev_symm (nodeGlueEquiv hr C i m x)
    change ev0 ((nodeGlueEquiv hr C i m).symm (nodeGlueEquiv hr C i m x)) =
      ev1 (nodeGlueEquiv hr C i m x) at this
    rw [AlgEquiv.symm_apply_apply] at this; exact this.symm
  rw [show mvMaxIdeal (nodePt C 0 i m) =
      RingHom.ker (MvPolynomial.eval (nodePt C 0 i m)) from rfl,
    show mvMaxIdeal (nodePt C (Fin.last r) i m) =
      RingHom.ker (MvPolynomial.eval (nodePt C (Fin.last r) i m)) from rfl,
    map_ker_localization_away (sNode0 hr C i m) (MvPolynomial.eval (nodePt C 0 i m))
      (isUnit_iff_ne_zero.mpr (sNode0_eval_ne_zero hr C i m)),
    map_ker_localization_away (sNode1 hr C i m) (MvPolynomial.eval (nodePt C (Fin.last r) i m))
      (isUnit_iff_ne_zero.mpr (sNode1_eval_ne_zero hr C i m))]
  ext y
  rw [Ideal.mem_map_iff_of_surjective (nodeGlueEquiv hr C i m).toRingHom
    (nodeGlueEquiv hr C i m).surjective]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (RingHom.congr_fun hev_eq x).trans hx,
    fun hy ↦ ⟨(nodeGlueEquiv hr C i m).symm y, (RingHom.congr_fun hev_symm y).trans hy,
      AlgEquiv.apply_symm_apply _ y⟩⟩

/-- On `D(sNode1)`, the maximal ideal of `nodePt C (Fin.last r) i m` equals the sum of the
spine and tooth component ideals. -/
theorem map_mvMaxIdeal_eq_sup_sNode1 (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) :
    Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode1 hr C i m)))
      (mvMaxIdeal (nodePt C (Fin.last r) i m)) =
    Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode1 hr C i m)))
        (compIdeal1 C 0) ⊔
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode1 hr C i m)))
        (compIdeal1 C i.succ) := by
  rw [← map_mvMaxIdeal_nodeGlueEquiv hr C i m, map_mvMaxIdeal_eq_sup_sNode0 hr C i m,
    Ideal.map_sup, map_compIdeal0_nodeGlueEquiv hr C i m 0,
    map_compIdeal0_nodeGlueEquiv hr C i m i.succ]

/-- Every component ideal `compIdeal1 C β` with `β ≠ 0, i.succ` becomes `⊤` on `D(sNode1)`. -/
theorem sNode1_other_compIdeal_eq_top (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) (β : Fin (s + 1)) (h0 : β ≠ 0) (hi : β ≠ i.succ) :
    Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode1 hr C i m)))
      (compIdeal1 C β) = ⊤ := by
  rw [← map_compIdeal0_nodeGlueEquiv hr C i m β, sNode0_other_compIdeal_eq_top hr C i m β h0 hi,
    Ideal.map_top]

/-- On `D(sNode1)`, `combIdeal1 C` is generated by the transported regular sequence
`nodeGlueEquiv ∘ algebraMap ∘ nodeSeq0`. -/
theorem map_combIdeal1_sNode1 (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) :
    Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode1 hr C i m)))
      (combIdeal1 C) =
      Ideal.span (Set.range ((nodeGlueEquiv hr C i m) ∘
        algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m)) ∘
        nodeSeq0 hr C i m)) := by
  rw [← map_combIdeal0_nodeGlueEquiv hr C i m, map_combIdeal0_sNode0 hr C i m, Ideal.map_span]
  congr 1; ext x
  simp only [Set.mem_image, Set.mem_range, Function.comp_apply]
  exact ⟨fun ⟨_, ⟨j, rfl⟩, hx⟩ ↦ ⟨j, hx⟩, fun ⟨j, hj⟩ ↦ ⟨_, ⟨j, rfl⟩, hj⟩⟩

/-- The transported `r - 1`-tuple `nodeGlueEquiv ∘ algebraMap ∘ nodeSeq0` is a regular sequence
on `D(sNode1)`. -/
theorem isRegSeq_nodeSeq1 (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) :
    IsRegSeq ((nodeGlueEquiv hr C i m) ∘
      algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m)) ∘
      nodeSeq0 hr C i m) :=
  (isRegSeq_nodeSeq0 hr C i m).of_equiv (nodeGlueEquiv hr C i m).toRingEquiv

end NodeGluing

end AlgebraicGeometry
