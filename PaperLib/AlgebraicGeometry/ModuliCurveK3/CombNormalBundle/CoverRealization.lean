module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombNormalCharts.EvalRange
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CombNormalCharts.Realization

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

/-!
# Affine Cover Gluing and Node Evaluation for `RealizesQ`

For an aligned nodal rational comb `C : RationalComb k r s` (`r ≥ 2`), this module establishes
Zariski cover gluing for the normal-coordinate predicate `RealizesQ` and the converse evaluation
formulas at nodal opens:

1. **Cover descent** (`realizesQ_of_cover_glue`): a global normal section realizing `q` on every
   member of a finite affine cover realizes `q` on every principal open `Localization.Away f`.
2. **Global gluing** (`exists_global_glue_of_realizesQ`): local normal sections realizing the same
   tuple `q` on a finite affine cover glue to a global normal section realizing `q` everywhere.
3. **Node evaluation converse** (`realizesQ_nodeNormal0_eval_eq`): any node normal section on
   `D(sNode0 hr C i m)` satisfying `RealizesQ` evaluates to `nodeB0 * uFromQ X (q 0)` on
   `nodeB0 * nodeVerSp` and to `nodeA0 * uFromQ X (q i.succ)` on `nodeA0 * nodeVerTh`.

## Main declarations

* `AlgebraicGeometry.realizesQ_of_cover_glue`: propagation of `RealizesQ` from a finite affine
  cover to arbitrary principal opens `Localization.Away f`.
* `AlgebraicGeometry.exists_global_glue_of_realizesQ`: Zariski gluing of a family of local
  normal sections realizing a common coordinate tuple `q`.
* `AlgebraicGeometry.realizesQ_nodeNormal0_eval_eq`: evaluation identities for a `RealizesQ`
  normal section at a nodal open `D(sNode0 hr C i m)`.
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace AlgebraicGeometry

open PaperLib.AlgebraicGeometry (uFromQ)

section CoverRealizesQ

variable {k : Type*} [Field k] {r s : ℕ}

private theorem evLocCompQuot_smul (C : RationalComb k r s) (α : Fin (s + 1)) (row0 : Fin (r + 1))
    (I : Ideal (MvPolynomial (Fin r) k))
    (hI : I ≤ RingHom.ker (evChartComp C α row0).toRingHom)
    (f : MvPolynomial (Fin r) k) (hf : evChartComp C α row0 f ≠ 0)
    (c : Localization.Away f)
    (z : Localization.Away f ⧸
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away f)) I) :
    evLocCompQuot C α row0 I hI f hf (c • z) =
      evLocComp C α row0 f hf c * evLocCompQuot C α row0 I hI f hf z := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  change evLocCompQuot C α row0 I hI f hf (Ideal.Quotient.mk _ (c * y)) = _
  rw [evLocCompQuot_mk, evLocCompQuot_mk, map_mul]

/-- If a global normal section `ν : I →ₗ[P] (P ⧸ I)` realizes `q` on every member of a finite
affine cover `cov` (`I ⊔ Ideal.span (Set.range cov) = ⊤`), then its restriction to
`Localization.Away f` realizes `q` for every `f : P`. -/
theorem realizesQ_of_cover_glue (hr : 2 ≤ r) (C : RationalComb k r s) (row0 : Fin (r + 1))
    (hrow : ∀ α, compPoly C α row0 ≠ 0)
    (I : Ideal (MvPolynomial (Fin r) k))
    (hI : I = ⨅ β : Fin (s + 1), RingHom.ker (evChartComp C β row0).toRingHom)
    {ι : Type*} [Finite ι] (cov : ι → MvPolynomial (Fin r) k)
    (hcov : I ⊔ Ideal.span (Set.range cov) = ⊤)
    (q : Fin (s + 1) → Fin (r - 1) → RatFunc k)
    (ν : I →ₗ[MvPolynomial (Fin r) k] (MvPolynomial (Fin r) k ⧸ I))
    (hloc : ∀ u : ι, RealizesQ hr C row0 hrow I hI (cov u) q (restrictNormalAway I (cov u) ν))
    (f : MvPolynomial (Fin r) k) :
    RealizesQ hr C row0 hrow I hI f q (restrictNormalAway I f ν) := by
  classical
  cases nonempty_fintype ι
  let P := MvPolynomial (Fin r) k
  intro α hf
  have hI_le : I ≤ RingHom.ker (evChartComp C α row0).toRingHom := hI.le.trans (iInf_le _ α)
  obtain ⟨e, c, he, hsum⟩ := exists_partition_of_unity I cov hcov (fun _ ↦ 1)
  have hex_u : ∃ u : ι, evChartComp C α row0 (cov u) ≠ 0 := by
    by_contra hall
    have hall : ∀ u : ι, evChartComp C α row0 (cov u) = 0 :=
      fun u ↦ Classical.byContradiction fun hu ↦ hall ⟨u, hu⟩
    have h1 := congrArg (evChartComp C α row0) hsum
    rw [map_add, map_sum, map_one] at h1
    have he0 : evChartComp C α row0 e = 0 := hI_le he
    have hs0 : (∑ u : ι, evChartComp C α row0 (c u * cov u ^ 1)) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ by rw [map_mul, pow_one, hall u, mul_zero]
    rw [he0, hs0, add_zero] at h1
    exact zero_ne_one h1
  obtain ⟨u, hu⟩ := hex_u
  let L : P := compLin C α row0 0
  have hL : evChartComp C α row0 L ≠ 0 := evChartComp_compLin_ne_zero C α row0 (hrow α) 0
  have hfuL : evChartComp C α row0 (f * cov u * L) ≠ 0 := by
    rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero hf hu) hL
  have hfL : evChartComp C α row0 (f * L) ≠ 0 := by
    rw [map_mul]; exact mul_ne_zero hf hL
  have hreal_fu : RealizesQ hr C row0 hrow I hI (f * cov u) q
      (restrictNormalAway I (f * cov u) ν) := by
    rw [← restrictNormalOfDvd_restrictNormalAway I (dvd_mul_left (cov u) f) ν]
    exact realizesQ_restrictNormalOfDvd hr C row0 hrow I hI (dvd_mul_left (cov u) f) (hloc u)
  obtain ⟨d, hd_ne, hd_mem, h_eq⟩ := hreal_fu α (by rw [map_mul]; exact mul_ne_zero hf hu)
  obtain ⟨n, p, hdp⟩ := IsLocalization.Away.surj (f * cov u * L) d
  have hp_ne : evChartComp C α row0 p ≠ 0 := by
    have h := congrArg (evLocComp C α row0 (f * cov u * L) hfuL) hdp
    rw [map_mul, map_pow, evLocComp_algebraMap, evLocComp_algebraMap] at h
    rw [← h]
    exact mul_ne_zero hd_ne (pow_ne_zero n hfuL)
  have hgen_surj : ∀ l : Fin (r - 1), ∃ (kl : ℕ) (gl : P),
      compLocalGen0 hr C α row0 l * algebraMap P _ L ^ kl = algebraMap P _ gl := fun l ↦
    IsLocalization.Away.surj L (compLocalGen0 hr C α row0 l)
  choose kl gl hgl using hgen_surj
  have hpgl_mem : ∀ l : Fin (r - 1), ∃ ml : ℕ, (f * cov u * L) ^ ml * (p * gl l) ∈ I := fun l ↦ by
    have h1 : algebraMap P (Localization.Away (f * cov u * L)) (p * gl l) ∈
        Ideal.map (algebraMap P (Localization.Away (f * cov u * L))) I := by
      have hmul : algebraMap P (Localization.Away (f * cov u * L)) (p * gl l) =
          algebraMap P _ (f * cov u * L) ^ n * algebraMap P _ L ^ kl l *
            (d * locAwayLiftOfDvd (dvd_mul_left L (f * cov u)) (compLocalGen0 hr C α row0 l)) := by
        have hgl' := congrArg (locAwayLiftOfDvd (dvd_mul_left L (f * cov u))) (hgl l)
        rw [map_mul, map_pow, locAwayLiftOfDvd_algebraMap, locAwayLiftOfDvd_algebraMap] at hgl'
        rw [map_mul, ← hdp, ← hgl']; ring
      rw [hmul]
      exact Ideal.mul_mem_left _ _ (hd_mem l)
    obtain ⟨⟨⟨a, ha⟩, ⟨_, m1, rfl⟩⟩, hmul⟩ :=
      (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers (f * cov u * L)) _).mp h1
    have heq : algebraMap P (Localization.Away (f * cov u * L))
        ((f * cov u * L) ^ m1 * (p * gl l)) =
        algebraMap P (Localization.Away (f * cov u * L)) a := by
      rw [map_mul, map_pow]
      exact (mul_comm (algebraMap P (Localization.Away (f * cov u * L)) (f * cov u * L) ^ m1)
        _).trans (by simpa [map_pow] using hmul)
    rw [IsLocalization.eq_iff_exists (Submonoid.powers (f * cov u * L))] at heq
    obtain ⟨⟨_, m2, rfl⟩, hm2⟩ := heq
    refine ⟨m2 + m1, ?_⟩
    dsimp only at hm2
    rw [pow_add, mul_assoc, hm2]
    exact Ideal.mul_mem_left I _ ha
  choose ml hml using hpgl_mem
  let M : ℕ := Finset.univ.sup ml
  let d' : Localization.Away (f * L) := algebraMap P _ (cov u ^ M * p)
  have hd'_mem : ∀ l : Fin (r - 1),
      d' * locAwayLiftOfDvd (dvd_mul_left L f) (compLocalGen0 hr C α row0 l) ∈
        Ideal.map (algebraMap P (Localization.Away (f * L))) I := fun l ↦ by
    have hle : ml l ≤ M := Finset.le_sup (Finset.mem_univ l)
    have hI_M : (f * L) ^ M * ((cov u ^ M * p) * gl l) ∈ I := by
      have hfac : (f * L) ^ M * ((cov u ^ M * p) * gl l) =
          (f * cov u * L) ^ (M - ml l) * ((f * cov u * L) ^ ml l * (p * gl l)) := by
        rw [← mul_assoc ((f * cov u * L) ^ (M - ml l)), ← pow_add, Nat.sub_add_cancel hle]
        ring
      rw [hfac]
      exact Ideal.mul_mem_left I _ (hml l)
    have hgl' := congrArg (locAwayLiftOfDvd (dvd_mul_left L f)) (hgl l)
    rw [map_mul, map_pow, locAwayLiftOfDvd_algebraMap, locAwayLiftOfDvd_algebraMap] at hgl'
    have hinv_fL : IsLocalization.Away.invSelf (f * L) *
        algebraMap P (Localization.Away (f * L)) (f * L) = 1 :=
      (mul_comm (IsLocalization.Away.invSelf (f * L)) _).trans (IsLocalization.Away.mul_invSelf _)
    have hinv_L : locAwayLiftOfDvd (dvd_mul_left L f) (IsLocalization.Away.invSelf L) *
        algebraMap P (Localization.Away (f * L)) L = 1 := by
      have hm : IsLocalization.Away.invSelf L * algebraMap P (Localization.Away L) L = 1 :=
        (mul_comm (IsLocalization.Away.invSelf L) _).trans (IsLocalization.Away.mul_invSelf L)
      rw [← locAwayLiftOfDvd_algebraMap (dvd_mul_left L f) L, ← map_mul, hm, map_one]
    have hgen_eq : d' * locAwayLiftOfDvd (dvd_mul_left L f) (compLocalGen0 hr C α row0 l) =
        (IsLocalization.Away.invSelf (f * L)) ^ M *
          (locAwayLiftOfDvd (dvd_mul_left L f) (IsLocalization.Away.invSelf L)) ^ kl l *
          algebraMap P (Localization.Away (f * L)) ((f * L) ^ M * ((cov u ^ M * p) * gl l)) := by
      rw [map_mul, map_mul, map_pow, ← hgl']
      dsimp only [d']
      have h1 : (IsLocalization.Away.invSelf (f * L)) ^ M *
          algebraMap P (Localization.Away (f * L)) (f * L) ^ M = 1 := by
        rw [← mul_pow, hinv_fL, one_pow]
      have h2 : (locAwayLiftOfDvd (dvd_mul_left L f) (IsLocalization.Away.invSelf L)) ^ kl l *
          algebraMap P (Localization.Away (f * L)) L ^ kl l = 1 := by
        rw [← mul_pow, hinv_L, one_pow]
      calc d' * locAwayLiftOfDvd (dvd_mul_left L f) (compLocalGen0 hr C α row0 l)
          = ((IsLocalization.Away.invSelf (f * L)) ^ M *
              algebraMap P (Localization.Away (f * L)) (f * L) ^ M) *
            ((locAwayLiftOfDvd (dvd_mul_left L f) (IsLocalization.Away.invSelf L)) ^ kl l *
              algebraMap P (Localization.Away (f * L)) L ^ kl l) *
            (d' * locAwayLiftOfDvd (dvd_mul_left L f) (compLocalGen0 hr C α row0 l)) := by
            rw [h1, h2, one_mul, one_mul]
        _ = _ := by dsimp only [d']; ring
    rw [hgen_eq]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hI_M)
  have hdvd_fL : f * L ∣ f * cov u * L := ⟨cov u, by ring⟩
  refine ⟨d', ?_, hd'_mem, fun l ↦ ?_⟩
  · dsimp only [d']
    rw [evLocComp_algebraMap, map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero M hu) hp_ne
  · have hcomm : restrictNormalOfDvd I hdvd_fL
        (restrictNormalOfDvd I (dvd_mul_right f L) (restrictNormalAway I f ν)) =
      restrictNormalOfDvd I (dvd_mul_right (f * cov u) L)
        (restrictNormalAway I (f * cov u) ν) := by
      rw [restrictNormalOfDvd_restrictNormalAway, restrictNormalOfDvd_restrictNormalAway,
        restrictNormalOfDvd_restrictNormalAway]
    have hlift_gen : locAwayLiftOfDvd hdvd_fL
        (locAwayLiftOfDvd (dvd_mul_left L f) (compLocalGen0 hr C α row0 l)) =
      locAwayLiftOfDvd (dvd_mul_left L (f * cov u)) (compLocalGen0 hr C α row0 l) := by
      have hring : (locAwayLiftOfDvd hdvd_fL).comp (locAwayLiftOfDvd (dvd_mul_left L f)) =
          locAwayLiftOfDvd (dvd_mul_left L (f * cov u)) := by
        apply IsLocalization.ringHom_ext (Submonoid.powers L)
        refine RingHom.ext fun q ↦ ?_
        change locAwayLiftOfDvd hdvd_fL
            (locAwayLiftOfDvd (dvd_mul_left L f) (algebraMap P _ q)) =
          locAwayLiftOfDvd (dvd_mul_left L (f * cov u)) (algebraMap P _ q)
        rw [locAwayLiftOfDvd_algebraMap, locAwayLiftOfDvd_algebraMap, locAwayLiftOfDvd_algebraMap]
      exact RingHom.congr_fun hring (compLocalGen0 hr C α row0 l)
    let cMul : Localization.Away (f * cov u * L) :=
      algebraMap P _ (cov u ^ M) * algebraMap P _ (f * cov u * L) ^ n
    have hsub : (⟨locAwayLiftOfDvd hdvd_fL
          (d' * locAwayLiftOfDvd (dvd_mul_left L f) (compLocalGen0 hr C α row0 l)),
          by
            rw [← map_ideal_locAwayLiftOfDvd hdvd_fL I]
            exact Ideal.mem_map_of_mem _ (hd'_mem l)⟩ :
        Ideal.map (algebraMap P (Localization.Away (f * cov u * L))) I) =
        cMul • ⟨d * locAwayLiftOfDvd (dvd_mul_left L (f * cov u)) (compLocalGen0 hr C α row0 l),
          hd_mem l⟩ := by
      apply Subtype.ext
      change locAwayLiftOfDvd hdvd_fL _ = cMul * _
      rw [map_mul, hlift_gen]
      dsimp only [d', cMul]
      rw [locAwayLiftOfDvd_algebraMap, map_mul, ← hdp]
      ring
    have hev_lift := evLocCompQuot_restrictNormalOfDvd C α row0 I hI_le hdvd_fL hfuL
      (restrictNormalOfDvd I (dvd_mul_right f L) (restrictNormalAway I f ν))
      ⟨d' * locAwayLiftOfDvd (dvd_mul_left L f) (compLocalGen0 hr C α row0 l), hd'_mem l⟩
      (by rw [← map_ideal_locAwayLiftOfDvd hdvd_fL I]; exact Ideal.mem_map_of_mem _ (hd'_mem l))
    rw [← hev_lift, hcomm, hsub, LinearMap.map_smul, evLocCompQuot_smul, h_eq l, ← mul_assoc]
    congr 1
    dsimp only [d', cMul]
    rw [map_mul, evLocComp_algebraMap, map_pow, map_pow, evLocComp_algebraMap,
      evLocComp_algebraMap, map_mul (evChartComp C α row0) (cov u ^ M) p, map_pow]
    have h2 := congrArg (evLocComp C α row0 (f * cov u * L) hfuL) hdp
    rw [map_mul, map_pow, evLocComp_algebraMap, evLocComp_algebraMap] at h2
    rw [← h2]; ring

/-- Gluing a family of local normal sections all realizing the same `q` produces a global normal
section realizing `q` on every principal open `Localization.Away f`. -/
theorem exists_global_glue_of_realizesQ (hr : 2 ≤ r) (C : RationalComb k r s) (row0 : Fin (r + 1))
    (hrow : ∀ α, compPoly C α row0 ≠ 0)
    (I : Ideal (MvPolynomial (Fin r) k))
    (hI : I = ⨅ β : Fin (s + 1), RingHom.ker (evChartComp C β row0).toRingHom)
    {ι : Type*} [Finite ι] (cov : ι → MvPolynomial (Fin r) k)
    (hcov : I ⊔ Ideal.span (Set.range cov) = ⊤)
    (q : Fin (s + 1) → Fin (r - 1) → RatFunc k)
    (φ : ∀ u : ι,
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (cov u))) I
        →ₗ[Localization.Away (cov u)]
        (Localization.Away (cov u) ⧸
          Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (cov u))) I))
    (hφ : ∀ u : ι, RealizesQ hr C row0 hrow I hI (cov u) q (φ u)) :
    ∃ ν : I →ₗ[MvPolynomial (Fin r) k] (MvPolynomial (Fin r) k ⧸ I),
      (∀ u : ι, restrictNormalAway I (cov u) ν = φ u) ∧
      (∀ f : MvPolynomial (Fin r) k, RealizesQ hr C row0 hrow I hI f q
        (restrictNormalAway I f ν)) := by
  have hagree : ∀ u v : ι,
      restrictNormalOfDvd I (dvd_mul_right (cov u) (cov v)) (φ u) =
        restrictNormalOfDvd I (dvd_mul_left (cov v) (cov u)) (φ v) := fun u v ↦
    normalAway_eq_of_realizesQ hr C row0 hrow I hI (cov u * cov v)
      (realizesQ_restrictNormalOfDvd hr C row0 hrow I hI (dvd_mul_right (cov u) (cov v)) (hφ u))
      (realizesQ_restrictNormalOfDvd hr C row0 hrow I hI (dvd_mul_left (cov v) (cov u)) (hφ v))
  obtain ⟨ν, hν, _⟩ := exists_unique_glue_normal I cov hcov φ hagree
  refine ⟨ν, hν, realizesQ_of_cover_glue hr C row0 hrow I hI cov hcov q ν (fun u ↦ ?_)⟩
  rw [hν u]; exact hφ u

/-- Conversely to `realizesQ_of_nodeNormal0`, any node normal section on `D(sNode0 hr C i m)`
satisfying `RealizesQ` for `q` evaluates to `nodeB0 * uFromQ X (q 0)` on `nodeB0 * nodeVerSp`
and to `nodeA0 * uFromQ X (q i.succ)` on `nodeA0 * nodeVerTh`. -/
theorem realizesQ_nodeNormal0_eval_eq (hr : 2 ≤ r) (C : RationalComb k r s)
    (i : Fin s) (m : Fin (r + 2)) {q : Fin (s + 1) → Fin (r - 1) → RatFunc k}
    {φ :
      Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m)))
          (combIdeal0 C) →ₗ[Localization.Away (sNode0 hr C i m)]
        (Localization.Away (sNode0 hr C i m) ⧸
          Ideal.map (algebraMap (MvPolynomial (Fin r) k) (Localization.Away (sNode0 hr C i m)))
            (combIdeal0 C))}
    (hφ : RealizesQ hr C 0 (compF_ne_zero C) (combIdeal0 C) (combIdeal0_eq_iInf C)
      (sNode0 hr C i m) q φ) :
    (∀ l : Fin (r - 1),
      evLocCompQuot C 0 0 (combIdeal0 C) (combIdeal0_le_ker C 0)
        (sNode0 hr C i m) (sNode0_ev0_ne_zero hr C i m)
        (φ ⟨algebraMap (MvPolynomial (Fin r) k) _ (nodeB0 hr C i m) * nodeVerSp hr C i m l,
          nodeB0_mul_nodeVerSp_mem hr C i m l⟩) =
        ev0S hr C i m (algebraMap (MvPolynomial (Fin r) k) _ (nodeB0 hr C i m)) *
          uFromQ (algebraMap k[X] (RatFunc k) Polynomial.X) (q 0) l) ∧
    (∀ l : Fin (r - 1),
      evLocCompQuot C i.succ 0 (combIdeal0 C) (combIdeal0_le_ker C i.succ)
        (sNode0 hr C i m) (sNode0_ev1_ne_zero hr C i m)
        (φ ⟨algebraMap (MvPolynomial (Fin r) k) _ (nodeA0 hr C i m) * nodeVerTh hr C i m l,
          nodeA0_mul_nodeVerTh_mem hr C i m l⟩) =
        ev1S hr C i m (algebraMap (MvPolynomial (Fin r) k) _ (nodeA0 hr C i m)) *
          uFromQ (algebraMap k[X] (RatFunc k) Polynomial.X) (q i.succ) l) := by
  let P := MvPolynomial (Fin r) k
  let f := sNode0 hr C i m
  constructor
  · intro l
    obtain ⟨d, hd_ne, hd_mem, h_eq⟩ := hφ 0 (sNode0_ev0_ne_zero hr C i m)
    let f' := f * compLin C 0 0 0
    have hf' : evChartComp C 0 0 f' ≠ 0 :=
      evChartComp_mul_compLin0_ne_zero C 0 0 (compF_ne_zero C 0) (sNode0_ev0_ne_zero hr C i m)
    have hlift_sp : locAwayLiftOfDvd (dvd_mul_left (compLin C 0 0 0) f) (compLocalGen0 hr C 0 0 l) =
        locAwayLiftOfDvd (dvd_mul_right f (compLin C 0 0 0)) (nodeVerSp hr C i m l) := by
      change _ = locAwayLiftOfDvd (dvd_mul_right f (compLin C 0 0 0))
        (locAwayLiftOfDvd (compLin0_dvd_sNode0 hr C i m) (compLocalGen0 hr C 0 0 l))
      have hring : (locAwayLiftOfDvd (dvd_mul_right f (compLin C 0 0 0))).comp
          (locAwayLiftOfDvd (compLin0_dvd_sNode0 hr C i m)) =
          locAwayLiftOfDvd (dvd_mul_left (compLin C 0 0 0) f) := by
        apply IsLocalization.ringHom_ext (Submonoid.powers (compLin C 0 0 0))
        refine RingHom.ext fun p ↦ ?_
        simp only [RingHom.comp_apply, locAwayLiftOfDvd_algebraMap]
      exact (RingHom.congr_fun hring (compLocalGen0 hr C 0 0 l)).symm
    let b' : Localization.Away f' := algebraMap P _ (nodeB0 hr C i m)
    have hb'_eq : b' = locAwayLiftOfDvd (dvd_mul_right f (compLin C 0 0 0))
        (algebraMap P (Localization.Away f) (nodeB0 hr C i m)) :=
      (locAwayLiftOfDvd_algebraMap _ _).symm
    have hsub : (d • ⟨locAwayLiftOfDvd (dvd_mul_right f (compLin C 0 0 0))
          (algebraMap P (Localization.Away f) (nodeB0 hr C i m) * nodeVerSp hr C i m l),
          by
            rw [← map_ideal_locAwayLiftOfDvd (dvd_mul_right f (compLin C 0 0 0))]
            exact Ideal.mem_map_of_mem _ (nodeB0_mul_nodeVerSp_mem hr C i m l)⟩ :
        Ideal.map (algebraMap P (Localization.Away f')) (combIdeal0 C)) =
        b' • ⟨d * locAwayLiftOfDvd (dvd_mul_left (compLin C 0 0 0) f)
          (compLocalGen0 hr C 0 0 l), hd_mem l⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_smul, Submodule.coe_smul, smul_eq_mul, smul_eq_mul]
      dsimp only
      rw [map_mul, ← hb'_eq, ← hlift_sp]; ring
    have hval := congrArg (fun x ↦ evLocCompQuot C 0 0 (combIdeal0 C) (combIdeal0_le_ker C 0)
        f' hf' (restrictNormalOfDvd (combIdeal0 C) (dvd_mul_right f (compLin C 0 0 0)) φ x)) hsub
    rw [LinearMap.map_smul, LinearMap.map_smul, evLocCompQuot_smul, evLocCompQuot_smul] at hval
    have hev_r := evLocCompQuot_restrictNormalOfDvd C 0 0 (combIdeal0 C) (combIdeal0_le_ker C 0)
      (dvd_mul_right f (compLin C 0 0 0)) hf' φ
      ⟨algebraMap P _ (nodeB0 hr C i m) * nodeVerSp hr C i m l,
        nodeB0_mul_nodeVerSp_mem hr C i m l⟩
    rw [hev_r, h_eq l, hb'_eq,
      evLocComp_locAwayLiftOfDvd C 0 0 (dvd_mul_right f _) hf'] at hval
    apply mul_left_cancel₀ hd_ne
    calc evLocComp C 0 0 f' hf' d *
          evLocCompQuot C 0 0 (combIdeal0 C) (combIdeal0_le_ker C 0) f (sNode0_ev0_ne_zero hr C i m)
            (φ ⟨algebraMap P _ (nodeB0 hr C i m) * nodeVerSp hr C i m l,
              nodeB0_mul_nodeVerSp_mem hr C i m l⟩)
        = evLocComp C 0 0 f (sNode0_ev0_ne_zero hr C i m) (algebraMap P _ (nodeB0 hr C i m)) *
            (evLocComp C 0 0 f' hf' d *
              uFromQ (algebraMap k[X] (RatFunc k) Polynomial.X) (q 0) l) := hval
      _ = evLocComp C 0 0 f' hf' d *
            (ev0S hr C i m (algebraMap P _ (nodeB0 hr C i m)) *
              uFromQ (algebraMap k[X] (RatFunc k) Polynomial.X) (q 0) l) := by
          rw [ev0S_def]; ring
  · intro l
    obtain ⟨d, hd_ne, hd_mem, h_eq⟩ := hφ i.succ (sNode0_ev1_ne_zero hr C i m)
    let f' := f * compLin C i.succ 0 0
    have hf' : evChartComp C i.succ 0 f' ≠ 0 :=
      evChartComp_mul_compLin0_ne_zero C i.succ 0 (compF_ne_zero C i.succ)
        (sNode0_ev1_ne_zero hr C i m)
    have hlift_th : locAwayLiftOfDvd (dvd_mul_left (compLin C i.succ 0 0) f)
          (compLocalGen0 hr C i.succ 0 l) =
        locAwayLiftOfDvd (dvd_mul_right f (compLin C i.succ 0 0)) (nodeVerTh hr C i m l) := by
      change _ = locAwayLiftOfDvd (dvd_mul_right f (compLin C i.succ 0 0))
        (locAwayLiftOfDvd (compLinTooth_dvd_sNode0 hr C i m) (compLocalGen0 hr C i.succ 0 l))
      have hring : (locAwayLiftOfDvd (dvd_mul_right f (compLin C i.succ 0 0))).comp
          (locAwayLiftOfDvd (compLinTooth_dvd_sNode0 hr C i m)) =
          locAwayLiftOfDvd (dvd_mul_left (compLin C i.succ 0 0) f) := by
        apply IsLocalization.ringHom_ext (Submonoid.powers (compLin C i.succ 0 0))
        refine RingHom.ext fun p ↦ ?_
        simp only [RingHom.comp_apply, locAwayLiftOfDvd_algebraMap]
      exact (RingHom.congr_fun hring (compLocalGen0 hr C i.succ 0 l)).symm
    let a' : Localization.Away f' := algebraMap P _ (nodeA0 hr C i m)
    have ha'_eq : a' = locAwayLiftOfDvd (dvd_mul_right f (compLin C i.succ 0 0))
        (algebraMap P (Localization.Away f) (nodeA0 hr C i m)) :=
      (locAwayLiftOfDvd_algebraMap _ _).symm
    have hsub : (d • ⟨locAwayLiftOfDvd (dvd_mul_right f (compLin C i.succ 0 0))
          (algebraMap P (Localization.Away f) (nodeA0 hr C i m) * nodeVerTh hr C i m l),
          by
            rw [← map_ideal_locAwayLiftOfDvd (dvd_mul_right f (compLin C i.succ 0 0))]
            exact Ideal.mem_map_of_mem _ (nodeA0_mul_nodeVerTh_mem hr C i m l)⟩ :
        Ideal.map (algebraMap P (Localization.Away f')) (combIdeal0 C)) =
        a' • ⟨d * locAwayLiftOfDvd (dvd_mul_left (compLin C i.succ 0 0) f)
          (compLocalGen0 hr C i.succ 0 l), hd_mem l⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_smul, Submodule.coe_smul, smul_eq_mul, smul_eq_mul]
      dsimp only
      rw [map_mul, ← ha'_eq, ← hlift_th]; ring
    have hval := congrArg (fun x ↦ evLocCompQuot C i.succ 0 (combIdeal0 C)
        (combIdeal0_le_ker C i.succ) f' hf'
        (restrictNormalOfDvd (combIdeal0 C) (dvd_mul_right f (compLin C i.succ 0 0)) φ x)) hsub
    rw [LinearMap.map_smul, LinearMap.map_smul, evLocCompQuot_smul, evLocCompQuot_smul] at hval
    have hev_r := evLocCompQuot_restrictNormalOfDvd C i.succ 0 (combIdeal0 C)
      (combIdeal0_le_ker C i.succ) (dvd_mul_right f (compLin C i.succ 0 0)) hf' φ
      ⟨algebraMap P _ (nodeA0 hr C i m) * nodeVerTh hr C i m l,
        nodeA0_mul_nodeVerTh_mem hr C i m l⟩
    rw [hev_r, h_eq l, ha'_eq,
      evLocComp_locAwayLiftOfDvd C i.succ 0 (dvd_mul_right f _) hf'] at hval
    apply mul_left_cancel₀ hd_ne
    calc evLocComp C i.succ 0 f' hf' d *
          evLocCompQuot C i.succ 0 (combIdeal0 C) (combIdeal0_le_ker C i.succ) f
            (sNode0_ev1_ne_zero hr C i m)
            (φ ⟨algebraMap P _ (nodeA0 hr C i m) * nodeVerTh hr C i m l,
              nodeA0_mul_nodeVerTh_mem hr C i m l⟩)
        = evLocComp C i.succ 0 f (sNode0_ev1_ne_zero hr C i m) (algebraMap P _ (nodeA0 hr C i m)) *
            (evLocComp C i.succ 0 f' hf' d *
              uFromQ (algebraMap k[X] (RatFunc k) Polynomial.X) (q i.succ) l) := hval
      _ = evLocComp C i.succ 0 f' hf' d *
            (ev1S hr C i m (algebraMap P _ (nodeA0 hr C i m)) *
              uFromQ (algebraMap k[X] (RatFunc k) Polynomial.X) (q i.succ) l) := by
          rw [ev1S_def]; ring

end CoverRealizesQ

end AlgebraicGeometry
