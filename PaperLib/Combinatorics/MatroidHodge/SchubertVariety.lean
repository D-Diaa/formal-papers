module

public import PaperLib.Combinatorics.MatroidHodge.FreeCoextension
public import PaperLib.Combinatorics.MatroidHodge.Stratification
public import PaperLib.Combinatorics.MatroidHodge.WhitneyPolynomial

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Field.ProperSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Matroid Schubert Varieties, Ardila–Boocher Equations, and Flat Stratifications

Ardila–Boocher multilinear defining polynomials `ardilaBoocherPoly`, the matroid Schubert variety
$Y_L = \overline{L} \subseteq (\mathbb{P}^1(\mathbb{C}))^E$ (`Submodule.matroidSchubertVariety`),
its flat-and-restriction characterization, Zariski-closedness, irreducibility, and Huh–Wang
flat-indexed algebraic affine stratification (`Submodule.matroidSchubertStratification`) whose
$k$-dimensional stratum count equals the $k$-th Whitney number of the second kind
`Matroid.whitneySecond`.

## Main declarations

- `ardilaBoocherPoly`, `ardilaBoocherDeg`, `isMultihomogOnePoint_ardilaBoocherPoly`,
  `evalOnePointPi_ardilaBoocherPoly_coe`: Ardila–Boocher multilinear polynomials and evaluation.
- `Submodule.mem_realizedMatroid_closure_iff`, `Submodule.matroidSchubertVariety`,
  `Submodule.mem_matroidSchubertVariety_iff`,
  `Submodule.mem_matroidSchubertVariety_iff_ardilaBoocher`,
  `Submodule.isMultiprojZariskiClosed_matroidSchubertVariety`,
  `Submodule.isIrreducibleMultiprojSubvariety_matroidSchubertVariety`: matroid Schubert varieties,
  Ardila–Boocher equations, and Zariski irreducibility.
- `Submodule.schubertStratum`, `Submodule.closure_schubertStratum`,
  `Submodule.val_image_closure_schubertStratum`, `Submodule.matroidSchubertStratification`,
  `Submodule.isAlgebraicAffineStratification_matroidSchubert`,
  `Submodule.strataCount_matroidSchubert_eq_whitneySecond`: flat-indexed algebraic affine
  stratification of $Y_L$ and Whitney-number stratum counts.
-/

@[expose] public section

open Set Topology Filter

/-! ### 1. Ardila–Boocher Multilinear Defining Polynomials -/

section ArdilaBoocher

variable {E : Type*}

/-- Ardila–Boocher multilinear polynomial attached to a relation `c : E → ℂ` with support
$C = \{i \in E \mid c_i \ne 0\}$:
$P_c = \sum_{i \in C} c_i x_{i, 0} \prod_{j \in C \setminus \{i\}} x_{j, 1}$. -/
noncomputable def ardilaBoocherPoly [Fintype E] (c : E → ℂ) : MvPolynomial (E × Fin 2) ℂ :=
  let _ : DecidableEq E := Classical.decEq E
  let _ : DecidablePred (fun i : E ↦ c i ≠ 0) := Classical.decPred _
  let C : Finset E := Finset.univ.filter (fun i ↦ c i ≠ 0)
  ∑ i ∈ C, MvPolynomial.C (c i) * MvPolynomial.X (i, (0 : Fin 2)) *
    ∏ j ∈ C.erase i, MvPolynomial.X (j, (1 : Fin 2))

/-- Explicit sum expansion of `ardilaBoocherPoly` over the nonzero support of `c`. -/
@[simp, grind =] theorem ardilaBoocherPoly_eq [Fintype E] [DecidableEq E] (c : E → ℂ)
    [DecidablePred fun i : E ↦ c i ≠ 0] :
    ardilaBoocherPoly c =
      ∑ i ∈ Finset.univ.filter (fun i ↦ c i ≠ 0),
        MvPolynomial.C (c i) * MvPolynomial.X (i, (0 : Fin 2)) *
          ∏ j ∈ (Finset.univ.filter (fun i ↦ c i ≠ 0)).erase i,
            MvPolynomial.X (j, (1 : Fin 2)) := by
  dsimp only [ardilaBoocherPoly]
  refine Finset.sum_congr (by ext; simp) fun i _ ↦ ?_
  congr 1
  exact Finset.prod_congr (by ext; simp [Finset.mem_erase, Finset.mem_filter]) fun _ _ ↦ rfl

/-- Multidegree $d_c : E \to \mathbb{N}$ of `ardilaBoocherPoly c` ($1$ on $\{i \mid c_i \ne 0\}$
and $0$ elsewhere). -/
noncomputable def ardilaBoocherDeg (c : E → ℂ) (i : E) : ℕ :=
  @ite _ (c i ≠ 0) (Classical.propDecidable _) 1 0

/-- Pointwise evaluation of `ardilaBoocherDeg`. -/
@[simp, grind =] theorem ardilaBoocherDeg_apply (c : E → ℂ) (i : E) [Decidable (c i ≠ 0)] :
    ardilaBoocherDeg c i = if c i ≠ 0 then 1 else 0 := by
  dsimp only [ardilaBoocherDeg]; split_ifs <;> rfl

/-- `ardilaBoocherPoly c` is multihomogeneous of multidegree `ardilaBoocherDeg c`. -/
theorem isMultihomogOnePoint_ardilaBoocherPoly [Fintype E] (c : E → ℂ) :
    IsMultihomogOnePoint (ardilaBoocherDeg c) (ardilaBoocherPoly c) := by
  classical
  let C : Finset E := Finset.univ.filter fun i ↦ c i ≠ 0
  have hprod_mon : ∀ S : Finset E,
      ∏ j ∈ S, (MvPolynomial.X (j, (1 : Fin 2)) : MvPolynomial (E × Fin 2) ℂ) =
        MvPolynomial.monomial (∑ j ∈ S, Finsupp.single (j, (1 : Fin 2)) 1) 1 := fun S ↦ by
    refine Finset.induction_on S (by simp) fun a s has ih ↦ ?_
    rw [Finset.prod_insert has, Finset.sum_insert has, MvPolynomial.X, ih,
      MvPolynomial.monomial_mul_monomial, one_mul]
  have hterm : ∀ i ∈ C, IsMultihomogOnePoint (ardilaBoocherDeg c)
      (MvPolynomial.C (c i) * MvPolynomial.X (i, (0 : Fin 2)) *
        ∏ j ∈ C.erase i, MvPolynomial.X (j, (1 : Fin 2))) := fun i hiC ↦ by
    rw [hprod_mon (C.erase i), MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.monomial_mul_monomial, mul_one]
    intro m hm k
    obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    simp only [Finsupp.add_apply, Finsupp.finsetSum_apply]
    by_cases hki : k = i
    · subst hki
      have hci : c k ≠ 0 := (Finset.mem_filter.mp hiC).2
      have hs1 : (∑ j ∈ C.erase k, (Finsupp.single (j, (1 : Fin 2)) 1) (k, (1 : Fin 2))) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
      simp [hs1, hci]
    · by_cases hkC : k ∈ C
      · have hck : c k ≠ 0 := (Finset.mem_filter.mp hkC).2
        have hs1 : (∑ j ∈ C.erase i, (Finsupp.single (j, (1 : Fin 2)) 1) (k, (1 : Fin 2))) = 1 := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk; simp [hjk]
          · exact fun hnot ↦ absurd (Finset.mem_erase.mpr ⟨hki, hkC⟩) hnot
        simp [hs1, Ne.symm hki, hck]
      · have hck : ¬ (c k ≠ 0) := fun h ↦ hkC (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
        have hs1 : (∑ j ∈ C.erase i, (Finsupp.single (j, (1 : Fin 2)) 1) (k, (1 : Fin 2))) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hjk : j ≠ k := fun h ↦ hkC (h ▸ Finset.erase_subset i C hj)
            simp [hjk]
        simp [hs1, Ne.symm hki, hck]
  intro m hm k
  rw [ardilaBoocherPoly_eq] at hm
  obtain ⟨i, hiC, hmi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  exact hterm i hiC m hmi k

/-- On finite tuples $v \in \mathbb{C}^E$, `ardilaBoocherPoly c` evaluates to $\sum_i c_i v_i$. -/
@[simp] theorem evalOnePointPi_ardilaBoocherPoly_coe [Fintype E] (c v : E → ℂ) :
    evalOnePointPi (ardilaBoocherPoly c) (fun e ↦ (v e : OnePoint ℂ)) = ∑ e : E, c e * v e := by
  classical
  simp only [evalOnePointPi_def, ardilaBoocherPoly_eq, map_sum, map_mul, map_prod,
    MvPolynomial.eval_C, MvPolynomial.eval_X, onePointHomogCoord_coe, Matrix.cons_val_zero,
    Matrix.cons_val_one, Finset.prod_const_one, mul_one]
  exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hnot ↦ by
    have hci : c i = 0 := by_contra fun hne ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    rw [hci, zero_mul]

end ArdilaBoocher

/-! ### 2. Matroid Schubert Varieties and Ardila–Boocher Characterization -/

namespace Submodule

section RealizedMatroidClosure

variable {K : Type*} [Field K] {E : Type*}

private def coordRestrict (L : Submodule K (E → K)) (S : Set E) : L →ₗ[K] (S → K) where
  toFun x i := (x : E → K) i.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma dualCoannihilator_span_proj (L : Submodule K (E → K)) (S : Set E) :
    (span K ((fun e : E ↦ (LinearMap.proj (R := K) e).comp L.subtype) '' S)).dualCoannihilator =
      LinearMap.ker (coordRestrict L S) := by
  ext x
  simp only [mem_dualCoannihilator, LinearMap.mem_ker, funext_iff, coordRestrict,
    LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, Subtype.forall]
  refine ⟨fun h i hi ↦ h _ (subset_span (mem_image_of_mem _ hi)), fun h f hf ↦ ?_⟩
  refine span_induction ?_ (by simp) (fun u v _ _ hu hv ↦ by simp [hu, hv])
    (fun a u _ hu ↦ by simp [hu]) hf
  rintro _ ⟨i, hi, rfl⟩; exact h i hi

/-- Closure in `L.realizedMatroid` over any field `K` (finite `E`): `e ∈ cl(S)` iff every vector
in `L` vanishing on `S` also vanishes at `e`. -/
theorem mem_realizedMatroid_closure_iff [Finite E] (L : Submodule K (E → K)) (S : Set E) (e : E) :
    e ∈ L.realizedMatroid.closure S ↔ ∀ v ∈ L, (∀ i ∈ S, v i = 0) → v e = 0 := by
  let v : E → Module.Dual K L := fun i ↦ (LinearMap.proj (R := K) i).comp L.subtype
  have hmem : e ∈ L.realizedMatroid.closure S ↔ v e ∈ span K (v '' S) := by
    rw [realizedMatroid_def, Matroid.mem_vectorMatroid_closure_iff, inter_univ,
      and_iff_right (mem_univ e)]
  rw [hmem, ← Subspace.dualCoannihilator_dualAnnihilator_eq (W := span K (v '' S)),
    mem_dualAnnihilator, dualCoannihilator_span_proj]
  exact ⟨fun h x hx hxS ↦ h ⟨x, hx⟩ (funext fun i ↦ hxS i.1 i.2),
    fun h x hx ↦ h x.1 x.2 fun i hi ↦ congr_fun hx ⟨i, hi⟩⟩

private lemma realizedMatroid_rk_eq_finrank_range [Finite E] (L : Submodule K (E → K))
    (S : Set E) :
    L.realizedMatroid.rk S = Module.finrank K (LinearMap.range (coordRestrict L S)) := by
  let v : E → Module.Dual K L := fun i ↦ (LinearMap.proj (R := K) i).comp L.subtype
  have hdual := Subspace.finrank_add_finrank_dualCoannihilator_eq (span K (v '' S))
  have hrn := LinearMap.finrank_range_add_finrank_ker (coordRestrict L S)
  rw [dualCoannihilator_span_proj] at hdual
  rw [realizedMatroid_def, Matroid.vectorMatroid_rk_eq_finrank K v Set.univ S, inter_univ]
  omega

end RealizedMatroidClosure

section SchubertVariety

variable {E : Type*}

private noncomputable def coordMaskLinearMap (F : Set E) : (E → ℂ) →ₗ[ℂ] (E → ℂ) :=
  LinearMap.pi fun i : E ↦ @ite _ (i ∈ F) (Classical.propDecidable _) (LinearMap.proj i) 0

private lemma coordMaskLinearMap_apply (F : Set E) (u : E → ℂ) (i : E) [Decidable (i ∈ F)] :
    coordMaskLinearMap F u i = if i ∈ F then u i else 0 := by
  dsimp only [coordMaskLinearMap]; rw [LinearMap.pi_apply]; split_ifs <;> rfl

private lemma linearMap_apply_eq_sum_single [Fintype E] [DecidableEq E]
    (ψ : (E → ℂ) →ₗ[ℂ] ℂ) (v : E → ℂ) :
    ψ v = ∑ i : E, ψ (Pi.single i 1) * v i := by
  have hv : v = ∑ i : E, v i • Pi.single i (1 : ℂ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

/-- The **matroid Schubert variety** $Y_L = \overline{L} \subseteq (\mathbb{P}^1(\mathbb{C}))^E$
attached to a complex linear subspace $L \le \mathbb{C}^E$. -/
noncomputable def matroidSchubertVariety (L : Submodule ℂ (E → ℂ)) : Set (E → OnePoint ℂ) :=
  closure ((fun (v : E → ℂ) (e : E) ↦ (v e : OnePoint ℂ)) '' (L : Set (E → ℂ)))

/-- Definitional unfolding of `Submodule.matroidSchubertVariety`. -/
theorem matroidSchubertVariety_def (L : Submodule ℂ (E → ℂ)) :
    L.matroidSchubertVariety =
      closure ((fun (v : E → ℂ) (e : E) ↦ (v e : OnePoint ℂ)) '' (L : Set (E → ℂ))) := rfl

/-- Every vector $v \in L$ embeds as a finite point of $Y_L$. -/
theorem mem_matroidSchubertVariety_of_mem {L : Submodule ℂ (E → ℂ)} {v : E → ℂ} (hv : v ∈ L) :
    (fun e ↦ (v e : OnePoint ℂ)) ∈ L.matroidSchubertVariety :=
  subset_closure ⟨v, hv, rfl⟩

private lemma exists_mem_vanishing_flat_ne_zero [Finite E] (L : Submodule ℂ (E → ℂ))
    {F : Set E} (hF : L.realizedMatroid.IsFlat F) :
    ∃ w ∈ L, (∀ e ∈ F, w e = 0) ∧ (∀ e ∉ F, w e ≠ 0) := by
  classical
  cases nonempty_fintype E
  suffices ∀ S : Finset E, (∀ e ∈ S, e ∉ F) →
      ∃ w ∈ L, (∀ e ∈ F, w e = 0) ∧ (∀ e ∈ S, w e ≠ 0) by
    obtain ⟨w, hwL, hw0, hwne⟩ := this (Finset.univ.filter (· ∉ F)) fun _ h ↦
      (Finset.mem_filter.mp h).2
    exact ⟨w, hwL, hw0, fun e he ↦ hwne e (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩)⟩
  intro S
  refine Finset.induction_on S
    (fun _ ↦ ⟨0, L.zero_mem, fun _ _ ↦ rfl, fun _ h ↦ absurd h (by simp)⟩)
    fun a s has ih hdisj ↦ ?_
  obtain ⟨w, hwL, hw0, hwne⟩ := ih fun e he ↦ hdisj e (Finset.mem_insert_of_mem he)
  have haF : a ∉ F := hdisj a (Finset.mem_insert_self a s)
  have ha_ncl : a ∉ L.realizedMatroid.closure F := by rwa [hF.closure]
  rw [L.mem_realizedMatroid_closure_iff F a] at ha_ncl; push Not at ha_ncl
  obtain ⟨u, huL, hu0, hua⟩ := ha_ncl
  let bad : Finset ℂ := (insert a s).image fun j ↦ -(w j / u j)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨w + t • u, L.add_mem hwL (L.smul_mem t huL),
    fun e he ↦ by simp [hw0 e he, hu0 e he], fun j hj ↦ ?_⟩
  have hne_bad : t ≠ -(w j / u j) := fun h ↦
    ht (Finset.mem_image.mpr ⟨j, hj, h.symm⟩)
  by_cases huj : u j = 0
  · rcases Finset.mem_insert.mp hj with rfl | hjs
    · exact absurd huj hua
    · simpa [huj] using hwne j hjs
  · intro h0; apply hne_bad
    have h0' : w j + t * u j = 0 := by simpa using h0
    rw [← neg_div, eq_div_iff huj]
    exact eq_neg_of_add_eq_zero_right h0'

private lemma tendsto_add_nat_mul_infty {a b : ℂ} (hb : b ≠ 0) :
    Tendsto (fun n : ℕ ↦ ((a + (n : ℂ) * b : ℂ) : OnePoint ℂ)) atTop (𝓝 OnePoint.infty) := by
  refine OnePoint.tendsto_coe_infty.comp ?_
  rw [coclosedCompact_eq_cocompact, hasBasis_cocompact.tendsto_right_iff]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨N, hN⟩ := exists_nat_gt ((max R 0 + ‖a‖) / ‖b‖)
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn hmem ↦ ?_⟩
  have hle : ‖a + (n : ℂ) * b‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
  have hbpos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hmul : max R 0 + ‖a‖ < (n : ℝ) * ‖b‖ := by
    have h1 : (max R 0 + ‖a‖) / ‖b‖ < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
    exact (div_lt_iff₀ hbpos).mp h1
  have htri : (n : ℝ) * ‖b‖ - ‖a‖ ≤ ‖a + (n : ℂ) * b‖ := by
    have h1 := norm_sub_norm_le ((n : ℂ) * b) (-a)
    simpa [sub_neg_eq_add, add_comm, norm_mul, norm_natCast] using h1
  have : max R 0 < R := by linarith
  exact (le_max_left R 0).not_gt this

private lemma isFlat_finiteCoord_of_ardilaBoocher [Fintype E] (L : Submodule ℂ (E → ℂ))
    {y : E → OnePoint ℂ}
    (hy : ∀ c : E → ℂ, (∀ v ∈ L, ∑ e : E, c e * v e = 0) →
      evalOnePointPi (ardilaBoocherPoly c) y = 0) :
    L.realizedMatroid.IsFlat {e : E | y e ≠ OnePoint.infty} := by
  classical
  set F : Set E := {e : E | y e ≠ OnePoint.infty}
  have hv1 : ∀ j ∈ F, onePointHomogCoord (y j) 1 = 1 := fun j hj ↦ by
    cases h : y j with | infty => exact absurd h hj | coe _ => rfl
  let maskL : L →ₗ[ℂ] (E → ℂ) := coordMaskLinearMap F ∘ₗ L.subtype
  let W : Submodule ℂ (E → ℂ) := LinearMap.range maskL
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  rw [Matroid.isFlat_iff_closure_eq]
  refine subset_antisymm (fun e he ↦ ?_) (L.realizedMatroid.subset_closure F (subset_univ _))
  by_contra heF
  have hye : y e = OnePoint.infty := not_ne_iff.mp heF
  have hker : LinearMap.ker maskL ≤ LinearMap.ker (LinearMap.proj e ∘ₗ L.subtype) := fun x hx ↦
    (L.mem_realizedMatroid_closure_iff F e).mp he x.1 x.2 fun i hi ↦ by
      simpa [maskL, coordMaskLinearMap_apply, hi] using congr_fun hx i
  let g₀ : (L ⧸ LinearMap.ker maskL) →ₗ[ℂ] ℂ :=
    Submodule.liftQ _ (LinearMap.proj e ∘ₗ L.subtype) hker
  let ψ : (E → ℂ) →ₗ[ℂ] ℂ :=
    g₀ ∘ₗ maskL.quotKerEquivRange.symm.toLinearMap ∘ₗ W.projectionOnto W' hW'
  have hψ_mask : ∀ x : L, ψ (maskL x) = (x : E → ℂ) e := fun x ↦ by
    have hq : maskL.quotKerEquivRange.symm ⟨maskL x, LinearMap.mem_range_self _ x⟩ =
        Submodule.Quotient.mk x :=
      maskL.quotKerEquivRange.injective (by rw [LinearEquiv.apply_symm_apply]; rfl)
    change g₀ (maskL.quotKerEquivRange.symm (W.projectionOnto W' hW' (maskL x))) = _
    rw [Submodule.projectionOnto_apply_left hW' ⟨maskL x, LinearMap.mem_range_self _ x⟩, hq]; rfl
  let c : E → ℂ := fun i ↦ if i = e then 1 else if i ∈ F then -ψ (Pi.single i 1) else 0
  have hc_orth : ∀ v ∈ L, ∑ i : E, c i * v i = 0 := fun v hv ↦ by
    let x : L := ⟨v, hv⟩
    have hpt : ∀ i : E, c i * v i =
        (if i = e then v e else 0) - ψ (Pi.single i 1) * maskL x i := fun i ↦ by
      by_cases hie : i = e
      · subst hie; simp [c, maskL, coordMaskLinearMap_apply, heF, x]
      · by_cases hiF : i ∈ F <;> simp [c, maskL, coordMaskLinearMap_apply, hie, hiF, x]
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ e,
      ← linearMap_apply_eq_sum_single ψ (maskL x), hψ_mask x]; simp [x]
  have hzero := hy c hc_orth
  rw [evalOnePointPi_def, ardilaBoocherPoly_eq, map_sum] at hzero
  let C : Finset E := Finset.univ.filter fun i ↦ c i ≠ 0
  have heC : e ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ e, by simp [c]⟩
  have hsubC : C.erase e ⊆ Finset.univ.filter (· ∈ F) := fun j hj ↦ by
    obtain ⟨hje, hjC⟩ := Finset.mem_erase.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, by_contra fun hjF ↦
      (Finset.mem_filter.mp hjC).2 (by simp [c, hje, hjF])⟩
  rw [Finset.sum_eq_single e] at hzero
  · simp only [map_mul, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X, hye,
      onePointHomogCoord_infty, Matrix.cons_val_zero, mul_one] at hzero
    have hprod1 : (∏ j ∈ C.erase e, onePointHomogCoord (y j) 1) = 1 :=
      Finset.prod_eq_one fun j hj ↦ hv1 j (Finset.mem_filter.mp (hsubC hj)).2
    rw [hprod1, show c e = 1 by simp [c], mul_one] at hzero
    exact one_ne_zero hzero
  · intro i _ hie
    simp only [map_mul, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hprod0 : (∏ j ∈ C.erase i, onePointHomogCoord (y j) 1) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hie.symm, heC⟩) (by simp [hye])
    rw [hprod0, mul_zero]
  · exact fun hnot ↦ absurd heC hnot

private lemma mem_schubert_of_flat_and_lift [Finite E] (L : Submodule ℂ (E → ℂ))
    {y : E → OnePoint ℂ} (hF : L.realizedMatroid.IsFlat {e : E | y e ≠ OnePoint.infty})
    (hlift : ∃ v ∈ L, ∀ e, y e ≠ OnePoint.infty → (v e : OnePoint ℂ) = y e) :
    y ∈ L.matroidSchubertVariety := by
  obtain ⟨v, hvL, hv⟩ := hlift
  obtain ⟨w, hwL, hw0, hwne⟩ := exists_mem_vanishing_flat_ne_zero L hF
  have htend : Tendsto (fun n : ℕ ↦ fun e : E ↦
      (((v + (n : ℂ) • w) e : ℂ) : OnePoint ℂ)) atTop (𝓝 y) := by
    rw [tendsto_pi_nhds]; intro e
    by_cases he : y e ≠ OnePoint.infty
    · have hconst : (fun n : ℕ ↦ (((v + (n : ℂ) • w) e : ℂ) : OnePoint ℂ)) = fun _ ↦ y e :=
        funext fun n ↦ by simp [hw0 e he, hv e he]
      rw [hconst]; exact tendsto_const_nhds
    · have hye : y e = OnePoint.infty := not_ne_iff.mp he
      rw [hye]; simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
        tendsto_add_nat_mul_infty (a := v e) (hwne e he)
  exact mem_closure_of_tendsto htend (Eventually.of_forall fun n ↦
    ⟨v + (n : ℂ) • w, L.add_mem hvL (L.smul_mem (n : ℂ) hwL), rfl⟩)

private lemma flat_and_lift_of_ardilaBoocher [Fintype E] (L : Submodule ℂ (E → ℂ))
    {y : E → OnePoint ℂ}
    (hy : ∀ c : E → ℂ, (∀ v ∈ L, ∑ e : E, c e * v e = 0) →
      evalOnePointPi (ardilaBoocherPoly c) y = 0) :
    L.realizedMatroid.IsFlat {e : E | y e ≠ OnePoint.infty} ∧
      ∃ v ∈ L, ∀ e, y e ≠ OnePoint.infty → (v e : OnePoint ℂ) = y e := by
  classical
  set F : Set E := {e : E | y e ≠ OnePoint.infty}
  have hy_fin : ∀ i ∈ F, ((onePointToComplex (y i) : ℂ) : OnePoint ℂ) = y i := fun i hi ↦ by
    cases h : y i with | infty => exact absurd h hi | coe _ => rfl
  have hv1 : ∀ j ∈ F, onePointHomogCoord (y j) 1 = 1 := fun j hj ↦ by
    cases h : y j with | infty => exact absurd h hj | coe _ => rfl
  have hu0 : ∀ j ∈ F, onePointHomogCoord (y j) 0 = onePointToComplex (y j) := fun j hj ↦ by
    cases h : y j with | infty => exact absurd h hj | coe _ => rfl
  refine ⟨isFlat_finiteCoord_of_ardilaBoocher L hy, ?_⟩
  let maskL : L →ₗ[ℂ] (E → ℂ) := coordMaskLinearMap F ∘ₗ L.subtype
  let W : Submodule ℂ (E → ℂ) := LinearMap.range maskL
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  let w : E → ℂ := fun i ↦ if i ∈ F then onePointToComplex (y i) else 0
  by_cases hwW : w ∈ W
  · obtain ⟨⟨v, hvL⟩, hv⟩ := hwW
    refine ⟨v, hvL, fun i hi ↦ ?_⟩
    have hiF : i ∈ F := hi
    have hvi : v i = onePointToComplex (y i) := by
      have h0 := congr_fun hv i
      simp only [maskL, LinearMap.comp_apply, Submodule.coe_subtype, coordMaskLinearMap_apply,
        w, hiF, ↓reduceIte] at h0
      exact h0
    rw [hvi, hy_fin i hiF]
  · exfalso
    let p' : (E → ℂ) →ₗ[ℂ] W' := W'.projectionOnto W hW'.symm
    have hp'w : p' w ≠ 0 := fun h0 ↦ by
      have hker : w ∈ LinearMap.ker p' := h0
      rw [Submodule.ker_projectionOnto hW'.symm] at hker
      exact hwW hker
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : E, (p' w : E → ℂ) i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hp'w (Subtype.ext (funext hall))
    let ψ : (E → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj i₀ ∘ₗ W'.subtype ∘ₗ p'
    have hψ_W : ∀ x : L, ψ (maskL x) = 0 := fun x ↦ by
      have hker : maskL x ∈ LinearMap.ker p' := by
        rw [Submodule.ker_projectionOnto hW'.symm]; exact LinearMap.mem_range_self _ x
      have hp0 : p' (maskL x) = 0 := hker
      simp [ψ, hp0]
    let c : E → ℂ := fun i ↦ if i ∈ F then ψ (Pi.single i 1) else 0
    have hc_orth : ∀ v ∈ L, ∑ i : E, c i * v i = 0 := fun v hv ↦ by
      let x : L := ⟨v, hv⟩
      have hpt : ∀ i : E, c i * v i = ψ (Pi.single i 1) * maskL x i := fun i ↦ by
        by_cases hiF : i ∈ F <;> simp [c, maskL, coordMaskLinearMap_apply, hiF, x]
      simp_rw [hpt, ← linearMap_apply_eq_sum_single ψ (maskL x), hψ_W x]
    have hzero := hy c hc_orth
    rw [evalOnePointPi_def, ardilaBoocherPoly_eq, map_sum] at hzero
    let C : Finset E := Finset.univ.filter fun i ↦ c i ≠ 0
    have hsubC : C ⊆ Finset.univ.filter (· ∈ F) := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, by_contra fun hjF ↦
        (Finset.mem_filter.mp hj).2 (by simp [c, hjF])⟩
    have heval : (∑ i ∈ C, (MvPolynomial.eval
        (fun iv : E × Fin 2 ↦ onePointHomogCoord (y iv.1) iv.2))
        (MvPolynomial.C (c i) * MvPolynomial.X (i, (0 : Fin 2)) *
          ∏ j ∈ C.erase i, MvPolynomial.X (j, (1 : Fin 2)))) = ψ w := by
      have hcongr : ∀ i ∈ C, (MvPolynomial.eval
          (fun iv : E × Fin 2 ↦ onePointHomogCoord (y iv.1) iv.2))
          (MvPolynomial.C (c i) * MvPolynomial.X (i, (0 : Fin 2)) *
            ∏ j ∈ C.erase i, MvPolynomial.X (j, (1 : Fin 2))) = ψ (Pi.single i 1) * w i := by
        intro i hiC
        have hiF : i ∈ F := (Finset.mem_filter.mp (hsubC hiC)).2
        simp only [map_mul, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X, hu0 i hiF]
        have hprod1 : (∏ j ∈ C.erase i, onePointHomogCoord (y j) 1) = 1 :=
          Finset.prod_eq_one fun j hj ↦
            hv1 j (Finset.mem_filter.mp (hsubC (Finset.erase_subset i C hj))).2
        rw [hprod1, mul_one]; simp [c, w, hiF]
      rw [Finset.sum_congr rfl hcongr, linearMap_apply_eq_sum_single ψ w]
      refine Finset.sum_subset (Finset.subset_univ C) fun i _ hiC ↦ ?_
      by_cases hiF : i ∈ F
      · have hci0 : c i = 0 :=
          by_contra fun hne ↦ hiC (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        have hψ0 : ψ (Pi.single i 1) = 0 := by simpa [c, hiF] using hci0
        rw [hψ0, zero_mul]
      · simp [w, hiF]
    rw [heval] at hzero
    exact hi₀ hzero

/-- **Ardila–Boocher Multilinear Equations for $Y_L$** (Ardila–Boocher 2016): for finite $E$ and
any complex subspace $L \le \mathbb{C}^E$, `L.matroidSchubertVariety` is cut out inside
$(\mathbb{P}^1(\mathbb{C}))^E$ by `ardilaBoocherPoly c` for all linear relations $c \in L^\perp$. -/
theorem mem_matroidSchubertVariety_iff_ardilaBoocher [Fintype E] (L : Submodule ℂ (E → ℂ))
    (y : E → OnePoint ℂ) :
    y ∈ L.matroidSchubertVariety ↔
      ∀ c : E → ℂ, (∀ v ∈ L, ∑ e : E, c e * v e = 0) →
        evalOnePointPi (ardilaBoocherPoly c) y = 0 := by
  constructor
  · intro hy c hc
    have hcl : IsClosed {z : E → OnePoint ℂ | evalOnePointPi (ardilaBoocherPoly c) z = 0} :=
      (isMultihomogOnePoint_ardilaBoocherPoly c).isClosed_zeroLocus
    refine closure_minimal ?_ hcl hy
    rintro _ ⟨v, hvL, rfl⟩
    change evalOnePointPi (ardilaBoocherPoly c) (fun e ↦ (v e : OnePoint ℂ)) = 0
    rw [evalOnePointPi_ardilaBoocherPoly_coe, hc v hvL]
  · intro hy
    obtain ⟨hF, hlift⟩ := flat_and_lift_of_ardilaBoocher L hy
    exact mem_schubert_of_flat_and_lift L hF hlift

/-- Flat-and-restriction characterization of `Submodule.matroidSchubertVariety`: a point
$y \in (\mathbb{P}^1(\mathbb{C}))^E$ lies in $Y_L$ iff its finite-coordinate set
$F = \{e \mid y_e \ne \infty\}$ is a flat of `L.realizedMatroid` and $(y_e)_{e \in F}$ extends to
some $v \in L$. -/
theorem mem_matroidSchubertVariety_iff [Finite E] (L : Submodule ℂ (E → ℂ)) (y : E → OnePoint ℂ) :
    y ∈ L.matroidSchubertVariety ↔
      L.realizedMatroid.IsFlat {e : E | y e ≠ OnePoint.infty} ∧
        ∃ v ∈ L, ∀ e, y e ≠ OnePoint.infty → (v e : OnePoint ℂ) = y e := by
  cases nonempty_fintype E
  exact ⟨fun hy ↦ flat_and_lift_of_ardilaBoocher L
      ((L.mem_matroidSchubertVariety_iff_ardilaBoocher y).mp hy),
    fun ⟨hF, hlift⟩ ↦ mem_schubert_of_flat_and_lift L hF hlift⟩

/-- `L.matroidSchubertVariety` is multiprojective Zariski-closed in $(\mathbb{P}^1(\mathbb{C}))^E$
for every finite type $E$ and subspace $L \le \mathbb{C}^E$. -/
theorem isMultiprojZariskiClosed_matroidSchubertVariety [Finite E] (L : Submodule ℂ (E → ℂ)) :
    IsMultiprojZariskiClosed L.matroidSchubertVariety := by
  cases nonempty_fintype E
  refine ⟨{p : (E → ℕ) × MvPolynomial (E × Fin 2) ℂ |
      ∃ c : E → ℂ, (∀ v ∈ L, ∑ e : E, c e * v e = 0) ∧
        p = (ardilaBoocherDeg c, ardilaBoocherPoly c)}, ?_, ?_⟩
  · rintro _ ⟨c, _, rfl⟩; exact isMultihomogOnePoint_ardilaBoocherPoly c
  · ext y
    rw [L.mem_matroidSchubertVariety_iff_ardilaBoocher y]
    exact ⟨fun h p ⟨c, hc, hp⟩ ↦ hp ▸ h c hc,
      fun h c hc ↦ h (ardilaBoocherDeg c, ardilaBoocherPoly c) ⟨c, hc, rfl⟩⟩

/-- `L.matroidSchubertVariety` is an irreducible multiprojective subvariety of
$(\mathbb{P}^1(\mathbb{C}))^E$ for every finite type $E$ and subspace $L \le \mathbb{C}^E$. -/
theorem isIrreducibleMultiprojSubvariety_matroidSchubertVariety [Finite E]
    (L : Submodule ℂ (E → ℂ)) :
    IsIrreducibleMultiprojSubvariety L.matroidSchubertVariety := by
  let φ : (E → ℂ) → (E → OnePoint ℂ) := fun v e ↦ (v e : OnePoint ℂ)
  refine ⟨⟨φ 0, mem_matroidSchubertVariety_of_mem L.zero_mem⟩,
    L.isMultiprojZariskiClosed_matroidSchubertVariety, ?_⟩
  intro Z₁ Z₂ hZ₁ hZ₂ hcov
  by_contra hnot; push Not at hnot; obtain ⟨hnot₁, hnot₂⟩ := hnot
  obtain ⟨_, ⟨x₁, hx₁L, rfl⟩, hx₁⟩ := Set.not_subset.mp fun h ↦
    hnot₁ (closure_minimal h hZ₁.isClosed)
  obtain ⟨_, ⟨x₂, hx₂L, rfl⟩, hx₂⟩ := Set.not_subset.mp fun h ↦
    hnot₂ (closure_minimal h hZ₂.isClosed)
  obtain ⟨S₁, _, hS₁⟩ := hZ₁; obtain ⟨S₂, _, hS₂⟩ := hZ₂
  rw [hS₁] at hx₁; simp only [mem_ofPred_eq, not_forall] at hx₁; obtain ⟨p₁, hp₁S, hp₁⟩ := hx₁
  rw [hS₂] at hx₂; simp only [mem_ofPred_eq, not_forall] at hx₂; obtain ⟨p₂, hp₂S, hp₂⟩ := hx₂
  let lm : E × Fin 2 → Polynomial ℂ := fun iv ↦
    if iv.2 = 0 then Polynomial.C (x₁ iv.1) + Polynomial.C (x₂ iv.1 - x₁ iv.1) * Polynomial.X else 1
  let P₁ := MvPolynomial.aeval lm p₁.2; let P₂ := MvPolynomial.aeval lm p₂.2
  have hev : ∀ (f : MvPolynomial (E × Fin 2) ℂ) (t : ℂ),
      (MvPolynomial.aeval lm f).eval t = evalOnePointPi f (φ (x₁ + t • (x₂ - x₁))) := by
    intro f t; let ev : Polynomial ℂ →ₐ[ℂ] ℂ := Polynomial.aeval t
    have hc : Polynomial.eval t (MvPolynomial.aeval lm f) = (ev.comp (MvPolynomial.aeval lm)) f :=
      (Polynomial.aeval_def t _).symm
    rw [hc, MvPolynomial.comp_aeval, evalOnePointPi_def, ← MvPolynomial.aeval_eq_eval]
    congr 1; ext ⟨i, k⟩; fin_cases k <;> simp [lm, ev, φ]; ring
  have hP₁ : P₁ ≠ 0 := fun h0 ↦ hp₁ (by
    have h := hev p₁.2 0; simp only [zero_smul, add_zero] at h
    rw [← h, show MvPolynomial.aeval lm p₁.2 = P₁ from rfl, h0, Polynomial.eval_zero])
  have hP₂ : P₂ ≠ 0 := fun h0 ↦ hp₂ (by
    have h := hev p₂.2 1; simp only [one_smul, add_sub_cancel] at h
    rw [← h, show MvPolynomial.aeval lm p₂.2 = P₂ from rfl, h0, Polynomial.eval_zero])
  obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset (P₁ * P₂).roots.toFinset
  have hne : (P₁ * P₂).eval t₀ ≠ 0 := fun h0 ↦
    ht₀ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (mul_ne_zero hP₁ hP₂)).mpr h0))
  rw [Polynomial.eval_mul] at hne
  have hy_mem : φ (x₁ + t₀ • (x₂ - x₁)) ∈ L.matroidSchubertVariety :=
    mem_matroidSchubertVariety_of_mem (L.add_mem hx₁L (L.smul_mem t₀ (L.sub_mem hx₂L hx₁L)))
  rcases hcov hy_mem with hz₁ | hz₂
  · rw [hS₁] at hz₁; exact (mul_ne_zero_iff.mp hne).1 ((hev p₁.2 t₀).trans (hz₁ p₁ hp₁S))
  · rw [hS₂] at hz₂; exact (mul_ne_zero_iff.mp hne).2 ((hev p₂.2 t₀).trans (hz₂ p₂ hp₂S))

end SchubertVariety

/-! ### 3. Flat-Indexed Algebraic Affine Stratification of $Y_L$ -/

section SchubertStratification

variable {E : Type*}

/-- The stratum $U_F = \{y \in Y_L \mid \{e \in E \mid y_e \ne \infty\} = F\}$ of
`L.matroidSchubertVariety` indexed by a bundled flat `F : L.realizedMatroid.Flat`. -/
def schubertStratum (L : Submodule ℂ (E → ℂ)) (F : L.realizedMatroid.Flat) :
    Set L.matroidSchubertVariety :=
  {y : L.matroidSchubertVariety | {e : E | y.1 e ≠ OnePoint.infty} = (F : Set E)}

/-- Definitional unfolding of `Submodule.schubertStratum`. -/
theorem schubertStratum_def (L : Submodule ℂ (E → ℂ)) (F : L.realizedMatroid.Flat) :
    L.schubertStratum F =
      {y : L.matroidSchubertVariety | {e : E | y.1 e ≠ OnePoint.infty} = (F : Set E)} := rfl

/-- Membership characterization for `Submodule.schubertStratum`. -/
@[simp, grind =] theorem mem_schubertStratum {L : Submodule ℂ (E → ℂ)}
    {F : L.realizedMatroid.Flat} {y : L.matroidSchubertVariety} :
    y ∈ L.schubertStratum F ↔ {e : E | y.1 e ≠ OnePoint.infty} = (F : Set E) := Iff.rfl

/-- Stratum closure formula inside $Y_L$: $\overline{U_F} = \bigcup_{G \le F} U_G$. -/
theorem closure_schubertStratum [Finite E] (L : Submodule ℂ (E → ℂ))
    (F : L.realizedMatroid.Flat) :
    closure (L.schubertStratum F) =
      ⋃ (G : L.realizedMatroid.Flat) (_ : G ≤ F), L.schubertStratum G := by
  classical
  let Z_F : Set (E → OnePoint ℂ) := {y | ∀ j ∉ (F : Set E), y j = OnePoint.infty}
  have hZF_closed : IsClosed Z_F := (isMultiprojZariskiClosed_coord_infty_set (F : Set E)).isClosed
  refine subset_antisymm ?_ ?_
  · have hsub : L.schubertStratum F ⊆ Subtype.val ⁻¹' Z_F := fun y hy j hjF ↦
      not_ne_iff.mp fun hne ↦ hjF (hy ▸ hne)
    intro y hy
    have hyZ : y.1 ∈ Z_F := closure_minimal hsub (hZF_closed.preimage continuous_subtype_val) hy
    have hGy : L.realizedMatroid.IsFlat {e : E | y.1 e ≠ OnePoint.infty} :=
      ((L.mem_matroidSchubertVariety_iff y.1).mp y.2).1
    refine mem_iUnion₂.mpr ⟨⟨{e : E | y.1 e ≠ OnePoint.infty}, hGy⟩, ?_, rfl⟩
    intro e he; by_contra heF; exact he (hyZ e heF)
  · refine iUnion₂_subset fun G hGF y hyG ↦ ?_
    obtain ⟨_, v, hvL, hv⟩ := (L.mem_matroidSchubertVariety_iff y.1).mp y.2
    obtain ⟨w, hwL, hw0, hwne⟩ := exists_mem_vanishing_flat_ne_zero L G.isFlat
    let seq : ℕ → E → OnePoint ℂ := fun n e ↦
      if e ∈ (F : Set E) then (((v + (n : ℂ) • w) e : ℂ) : OnePoint ℂ) else OnePoint.infty
    have hseq_fin : ∀ n : ℕ, {e : E | seq n e ≠ OnePoint.infty} = (F : Set E) := fun n ↦ by
      ext e; by_cases heF : e ∈ (F : Set E) <;> simp [seq, heF]
    have hseq_mem : ∀ n : ℕ, seq n ∈ L.matroidSchubertVariety := fun n ↦ by
      rw [L.mem_matroidSchubertVariety_iff, hseq_fin n]
      refine ⟨F.isFlat, v + (n : ℂ) • w, L.add_mem hvL (L.smul_mem (n : ℂ) hwL), fun e he ↦ ?_⟩
      have heF : e ∈ F := by change e ∈ (F : Set E); rwa [← hseq_fin n]
      simp [seq, heF]
    have htend : Tendsto (fun n : ℕ ↦ (⟨seq n, hseq_mem n⟩ : L.matroidSchubertVariety))
        atTop (𝓝 y) := by
      rw [tendsto_subtype_rng, tendsto_pi_nhds]; intro e
      by_cases heG : e ∈ G
      · have heF : e ∈ F := hGF heG
        have hyne : y.1 e ≠ OnePoint.infty := (Set.ext_iff.mp hyG e).mpr heG
        have hconst : (fun n : ℕ ↦ seq n e) = fun _ ↦ y.1 e :=
          funext fun n ↦ by simp [seq, heF, hw0 e heG, hv e hyne]
        rw [hconst]; exact tendsto_const_nhds
      · have hye : y.1 e = OnePoint.infty :=
          not_ne_iff.mp fun hne ↦ heG ((Set.ext_iff.mp hyG e).mp hne)
        rw [hye]
        by_cases heF : e ∈ F
        · simp only [seq, SetLike.mem_coe, heF, ↓reduceIte, Pi.add_apply, Pi.smul_apply,
            smul_eq_mul]
          exact tendsto_add_nat_mul_infty (a := v e) (hwne e heG)
        · simp only [seq, SetLike.mem_coe, heF, ↓reduceIte]; exact tendsto_const_nhds
    exact mem_closure_of_tendsto htend (Eventually.of_forall fun n ↦ hseq_fin n)

/-- Image of a stratum closure in $(\mathbb{P}^1(\mathbb{C}))^E$ is the coordinate-infinity slice
$Y_L \cap \{y \mid \forall e \notin F,\, y_e = \infty\}$. -/
theorem val_image_closure_schubertStratum [Finite E] (L : Submodule ℂ (E → ℂ))
    (F : L.realizedMatroid.Flat) :
    Subtype.val '' closure (L.schubertStratum F) =
      L.matroidSchubertVariety ∩
        {y : E → OnePoint ℂ | ∀ e ∉ (F : Set E), y e = OnePoint.infty} := by
  rw [L.closure_schubertStratum F]
  ext y; constructor
  · rintro ⟨⟨y', hy'⟩, hmem, rfl⟩
    obtain ⟨G, hGF, hyG⟩ := mem_iUnion₂.mp hmem
    refine ⟨hy', fun e heF ↦ not_ne_iff.mp fun hne ↦ heF (hGF ((Set.ext_iff.mp hyG e).mp hne))⟩
  · rintro ⟨hyL, hyinf⟩
    refine ⟨⟨y, hyL⟩, ?_, rfl⟩
    have hGy := ((L.mem_matroidSchubertVariety_iff y).mp hyL).1
    exact mem_iUnion₂.mpr ⟨⟨{e : E | y e ≠ OnePoint.infty}, hGy⟩,
      fun e he ↦ by_contra fun heF ↦ he (hyinf e heF), rfl⟩

private noncomputable def schubertStratumHomeomorphRange [Finite E] (L : Submodule ℂ (E → ℂ))
    (F : L.realizedMatroid.Flat) :
    L.schubertStratum F ≃ₜ LinearMap.range (coordRestrict L (F : Set E)) where
  toFun x :=
    ⟨fun i ↦ onePointToComplex (x.1.1 i.1), by
      obtain ⟨_, v, hvL, hv⟩ := (L.mem_matroidSchubertVariety_iff x.1.1).mp x.1.2
      refine ⟨⟨v, hvL⟩, funext fun i ↦ ?_⟩
      have hi : x.1.1 i.1 ≠ OnePoint.infty := (Set.ext_iff.mp x.2 i.1).mpr i.2
      have hvi := hv i.1 hi
      change v i.1 = onePointToComplex (x.1.1 i.1)
      rw [← hvi]; rfl⟩
  invFun w :=
    let _ : DecidablePred (· ∈ (F : Set E)) := Classical.decPred _
    let y : E → OnePoint ℂ := fun e ↦
      if h : e ∈ (F : Set E) then (w.1 ⟨e, h⟩ : OnePoint ℂ) else OnePoint.infty
    have hyfin : {e : E | y e ≠ OnePoint.infty} = (F : Set E) := by
      ext e; by_cases h : e ∈ (F : Set E) <;> simp [y, h]
    have hyL : y ∈ L.matroidSchubertVariety := by
      rw [L.mem_matroidSchubertVariety_iff, hyfin]
      obtain ⟨⟨v, hvL⟩, hv⟩ := w.2
      refine ⟨F.isFlat, v, hvL, fun e he ↦ ?_⟩
      have heF : e ∈ (F : Set E) := by rwa [← hyfin]
      have hve : v e = w.1 ⟨e, heF⟩ := congr_fun hv ⟨e, heF⟩
      simp only [y, heF, ↓reduceDIte, hve]
    ⟨⟨y, hyL⟩, hyfin⟩
  left_inv x := Subtype.ext <| Subtype.ext <| funext fun e ↦ by
    dsimp only
    split_ifs with he
    · have hne : x.1.1 e ≠ OnePoint.infty := (Set.ext_iff.mp x.2 e).mpr he
      cases h : x.1.1 e with
      | infty => exact absurd h hne
      | coe z => rfl
    · exact (not_ne_iff.mp fun hne ↦ he ((Set.ext_iff.mp x.2 e).mp hne)).symm
  right_inv w := Subtype.ext <| funext fun ⟨e, he⟩ ↦ by
    dsimp only; simp [he]
  continuous_toFun := by
    refine Continuous.subtype_mk
      (continuous_pi fun i ↦ continuous_iff_continuousAt.mpr fun x ↦ ?_) _
    have hi : x.1.1 i.1 ≠ OnePoint.infty := (Set.ext_iff.mp x.2 i.1).mpr i.2
    exact ContinuousAt.comp (g := onePointToComplex) (f := fun z : L.schubertStratum F ↦ z.1.1 i.1)
      (continuousAt_onePointToComplex hi)
      (((continuous_apply i.1).comp continuous_subtype_val).comp
        continuous_subtype_val).continuousAt
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun e ↦ ?_) _) _
    split_ifs with he
    · exact OnePoint.continuous_coe.comp
        ((continuous_apply (⟨e, he⟩ : (F : Set E))).comp continuous_subtype_val)
    · exact continuous_const

/-- **Huh–Wang Flat-Indexed Affine Stratification** of $Y_L$: strata are indexed by flats
`F : L.realizedMatroid.Flat` with complex dimension `L.realizedMatroid.rk F`. -/
noncomputable def matroidSchubertStratification [Finite E] (L : Submodule ℂ (E → ℂ)) :
    AffineStratification L.matroidSchubertVariety L.realizedMatroid.rank where
  Index := L.realizedMatroid.Flat
  finiteIndex := inferInstance
  strata := L.schubertStratum
  stratDim F := L.realizedMatroid.rk (F : Set E)
  stratDim_le F := L.realizedMatroid.rk_le_rank (F : Set E)
  pairwiseDisjoint F₁ F₂ hne := Set.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne (SetLike.coe_injective (h₁.symm.trans h₂))
  iUnion_strata := by
    ext y; simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨⟨{e : E | y.1 e ≠ OnePoint.infty},
      ((L.mem_matroidSchubertVariety_iff y.1).mp y.2).1⟩, rfl⟩
  homeomorph_affine F := by
    refine ⟨(schubertStratumHomeomorphRange L F).trans
      (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℂ) ?_).toHomeomorph⟩
    rw [Module.finrank_pi, Fintype.card_fin, realizedMatroid_rk_eq_finrank_range]
  frontier F := by
    rintro x ⟨hxcl, hxF⟩
    rw [L.closure_schubertStratum F] at hxcl
    obtain ⟨G, hGF, hxG⟩ := mem_iUnion₂.mp hxcl
    have hne : G ≠ F := fun h ↦ hxF (h ▸ hxG)
    have hlt : L.realizedMatroid.rk (G : Set E) < L.realizedMatroid.rk (F : Set E) := by
      simpa only [Matroid.Flat.grade_nat_eq_rk] using
        grade_strictMono (𝕆 := ℕ) (lt_of_le_of_ne hGF hne)
    exact mem_iUnion₂.mpr ⟨G, hlt, hxG⟩

/-- Stratum evaluation of `Submodule.matroidSchubertStratification`. -/
@[simp, grind =] theorem matroidSchubertStratification_strata [Finite E]
    (L : Submodule ℂ (E → ℂ)) (F : L.realizedMatroid.Flat) :
    L.matroidSchubertStratification.strata F = L.schubertStratum F := rfl

/-- Stratum dimension evaluation of `Submodule.matroidSchubertStratification`. -/
@[simp, grind =] theorem matroidSchubertStratification_stratDim [Finite E]
    (L : Submodule ℂ (E → ℂ)) (F : L.realizedMatroid.Flat) :
    L.matroidSchubertStratification.stratDim F = L.realizedMatroid.rk (F : Set E) := rfl

/-- **Huh–Wang Algebraic Affine Stratification Theorem**: for every finite type $E$ and subspace
$L \le \mathbb{C}^E$, `L.matroidSchubertStratification` is an `IsAlgebraicAffineStratification` of
`L.matroidSchubertVariety` of complex dimension `L.realizedMatroid.rank`. -/
theorem isAlgebraicAffineStratification_matroidSchubert [Finite E] (L : Submodule ℂ (E → ℂ)) :
    IsAlgebraicAffineStratification L.matroidSchubertVariety L.realizedMatroid.rank
      L.matroidSchubertStratification := by
  refine ⟨L.isIrreducibleMultiprojSubvariety_matroidSchubertVariety, ?_, ?_⟩
  · refine ⟨(⊤ : L.realizedMatroid.Flat), by
        rw [matroidSchubertStratification_stratDim, Matroid.Flat.coe_top, Matroid.rk_ground], ?_⟩
    rw [matroidSchubertStratification_strata, L.closure_schubertStratum ⊤]
    ext y; simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨⟨{e : E | y.1 e ≠ OnePoint.infty},
      ((L.mem_matroidSchubertVariety_iff y.1).mp y.2).1⟩, le_top, rfl⟩
  · intro (F : L.realizedMatroid.Flat)
    exact ⟨{y : E → OnePoint ℂ | ∀ e ∉ (F : Set E), y e = OnePoint.infty},
      isMultiprojZariskiClosed_coord_infty_set (F : Set E),
      L.val_image_closure_schubertStratum F⟩

/-- The $k$-dimensional stratum count of `L.matroidSchubertStratification` equals the $k$-th
Whitney number of the second kind `L.realizedMatroid.whitneySecond k`. -/
@[simp, grind =] theorem strataCount_matroidSchubert_eq_whitneySecond [Finite E]
    (L : Submodule ℂ (E → ℂ)) (k : ℕ) :
    L.matroidSchubertStratification.strataCount k = L.realizedMatroid.whitneySecond k := rfl

end SchubertStratification

end Submodule
