module

public import PaperLib.Algebra.Group.MonoidModule.Basic
public import PaperLib.RingTheory.MvPowerSeries.Rational
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Multigraded Hilbert–Serre Theorem and Monoid-Module Hilbert Series

This module establishes the multigraded Hilbert–Serre rationality theorem for finitely generated
modules over polynomial rings graded by `ι →₀ ℕ`, together with its specialization to finitely
generated submodules of `(ι →₀ ℕ) × X` under finitely generated monoid actions (building on the
componentwise product actions and `SubAddAction` closure API in
`PaperLib.Algebra.Group.MonoidModule.Basic`):

* **General multigraded Hilbert–Serre theorem over `ℚ`**: Given `r : ℕ`, nonzero degree shifts
  `a : Fin r → (ι →₀ ℕ)`, an `MvPolynomial (Fin r) ℚ`-module `W` with `Module.Finite` and an
  internal direct-sum decomposition `DirectSum.IsInternal Wdeg` (`Wdeg : (ι →₀ ℕ) → Submodule ℚ W`)
  for which each `X j` shifts degree by `+ a j`:
  * every homogeneous piece `Wdeg e` is finite-dimensional over `ℚ`
    (`MvPowerSeries.module_finite_gradedComponent`);
  * by induction on `r` using the kernel and cokernel of multiplication by `X_r` and
    `MvPolynomial.isNoetherianRing`, the Hilbert series `MvPowerSeries.directSumHilbertSeries Wdeg`
    satisfies `(∏ j : Fin r, (1 - MvPolynomial.monomial (a j) 1)) * directSumHilbertSeries Wdeg = P`
    for some `P : MvPolynomial ι ℚ` (`MvPowerSeries.hilbert_serre`), whence it is rational
    (`MvPowerSeries.isRational_hilbertSeries_of_directSum`).
* **Monoid-module multigraded Hilbert–Serre theorem**: Given an additive action of a commutative
  monoid `M` on `X`, a finite set `N' ⊆ ((ι →₀ ℕ) × M)` with `∀ p ∈ N', p.1 ≠ 0`, and a finitely
  generated `SubAddAction (AddSubmonoid.closure N') ((ι →₀ ℕ) × X)` `Y`:
  * every graded fiber `MvPowerSeries.gradedFiber Y e := {x : X | (e, x) ∈ Y}` is finite
    (`MvPowerSeries.finite_gradedFiber`);
  * constructing `W := ↥Y →₀ ℚ` with the monoid action of `MvPolynomial (Fin r) ℚ` and lifting
    the rational numerator back from `ℚ` to `ℤ` yields
    `MvPowerSeries.exists_mul_prod_one_sub_monomial_eq_hilbertSeries`,
    `MvPowerSeries.isRational_hilbertSeries`, and `MvPowerSeries.isRational_hilbertSeries_rat`.
* **Finite-coordinate wrapper and witnesses**: Specialization to `(Fin d → ℕ) × M`
  (`MvPowerSeries.gradedFiberFin`, `MvPowerSeries.hilbertSeriesFin`,
  `MvPowerSeries.isRational_hilbertSeriesFin`,
  `MvPowerSeries.isRational_hilbertSeriesFin_of_pos`), together with a nontrivial positive witness
  (`(n + 1)`-coefficient series `(1 - X 0)⁻¹ ^ 2`) and negative sharpness witnesses for the
  `p.1 ≠ 0` and `0 < d` hypotheses.

## Main declarations

* `MvPowerSeries.directSumHilbertSeries`, `MvPowerSeries.directSumHilbertSeries_def`,
  `MvPowerSeries.coeff_directSumHilbertSeries`,
  `MvPowerSeries.module_finite_gradedComponent`, `MvPowerSeries.hilbert_serre`,
  `MvPowerSeries.isRational_hilbertSeries_of_directSum`
* `MvPowerSeries.gradedFiber`, `MvPowerSeries.gradedFiber_def`,
  `MvPowerSeries.mem_gradedFiber_iff`, `MvPowerSeries.finite_gradedFiber`,
  `MvPowerSeries.hilbertSeries`, `MvPowerSeries.hilbertSeries_def`,
  `MvPowerSeries.coeff_hilbertSeries`, `MvPowerSeries.map_intCast_hilbertSeries`,
  `MvPowerSeries.exists_mul_prod_one_sub_monomial_eq_hilbertSeries`,
  `MvPowerSeries.isRational_hilbertSeries`, `MvPowerSeries.isRational_hilbertSeries_rat`
* `MvPowerSeries.gradedFiberFin`, `MvPowerSeries.gradedFiberFin_def`,
  `MvPowerSeries.mem_gradedFiberFin_iff`, `MvPowerSeries.hilbertSeriesFin`,
  `MvPowerSeries.hilbertSeriesFin_def`, `MvPowerSeries.coeff_hilbertSeriesFin`,
  `MvPowerSeries.finite_gradedFiberFin`,
  `MvPowerSeries.exists_mul_prod_one_sub_monomial_eq_hilbertSeriesFin`,
  `MvPowerSeries.isRational_hilbertSeriesFin`, `MvPowerSeries.isRational_hilbertSeriesFin_of_pos`
* `MvPowerSeries.witnessSubAddAction`, `MvPowerSeries.natCard_gradedFiber_witnessSubAddAction`,
  `MvPowerSeries.isRational_hilbertSeries_witnessSubAddAction`,
  `MvPowerSeries.sharpnessZeroDegSubAddAction`,
  `MvPowerSeries.infinite_gradedFiber_sharpnessZeroDeg`,
  `MvPowerSeries.sharpnessDimZeroSubAddAction`,
  `MvPowerSeries.infinite_gradedFiberFin_sharpnessDimZero`
-/

@[expose] public section

noncomputable section

namespace MvPowerSeries

open scoped DirectSum PaperLib.Prod

/-! ### AddSubmonoid closure helper -/

section ClosureHelpers

private theorem mem_addSubmonoid_closure_range_iff {r : ℕ} {A : Type*} [AddCommMonoid A]
    (g : Fin r → A) {n : A} :
    n ∈ AddSubmonoid.closure (Set.range g) ↔
      ∃ c : Fin r →₀ ℕ, (c.sum fun j k ↦ k • g j) = n := by
  constructor
  · intro hn
    let Q : AddSubmonoid A :=
      { carrier := {x : A | ∃ c : Fin r →₀ ℕ, (c.sum fun j k ↦ k • g j) = x}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := by
          rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
          refine ⟨c₁ + c₂, ?_⟩
          rw [Finsupp.sum_add_index' (fun j ↦ zero_smul ℕ (g j))
            (fun j b₁ b₂ ↦ add_smul b₁ b₂ (g j))] }
    have hle : AddSubmonoid.closure (Set.range g) ≤ Q :=
      AddSubmonoid.closure_le.mpr (by rintro _ ⟨j, rfl⟩; exact ⟨Finsupp.single j 1, by simp⟩)
    exact hle hn
  · rintro ⟨c, rfl⟩
    rw [Finsupp.sum]
    refine Finset.sum_induction _ (fun z ↦ z ∈ AddSubmonoid.closure (Set.range g))
      (fun _ _ ha hb ↦ AddSubmonoid.add_mem _ ha hb) (AddSubmonoid.zero_mem _) fun j _ ↦ ?_
    exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self j)) _

end ClosureHelpers

/-! ### General multigraded Hilbert–Serre theorem over `ℚ` -/

section GeneralHilbertSerre

/-- The multigraded Hilbert series of an `(ι →₀ ℕ)`-graded `ℚ`-vector space `W = ⨁ e, Wdeg e`,
recording `Module.finrank ℚ (Wdeg e)` as the coefficient of `X ^ e`. -/
def directSumHilbertSeries {ι W : Type*} [AddCommGroup W] [Module ℚ W]
    (Wdeg : (ι →₀ ℕ) → Submodule ℚ W) : MvPowerSeries ι ℚ :=
  fun e ↦ (Module.finrank ℚ (Wdeg e) : ℚ)

/-- Unfolding formula for `MvPowerSeries.directSumHilbertSeries`. -/
theorem directSumHilbertSeries_def {ι W : Type*} [AddCommGroup W] [Module ℚ W]
    (Wdeg : (ι →₀ ℕ) → Submodule ℚ W) :
    directSumHilbertSeries Wdeg = fun e ↦ (Module.finrank ℚ (Wdeg e) : ℚ) :=
  rfl

@[simp]
theorem coeff_directSumHilbertSeries {ι W : Type*} [AddCommGroup W] [Module ℚ W]
    (Wdeg : (ι →₀ ℕ) → Submodule ℚ W) (e : ι →₀ ℕ) :
    coeff e (directSumHilbertSeries Wdeg) = (Module.finrank ℚ (Wdeg e) : ℚ) :=
  rfl

private lemma coe_symm_sum {κ W : Type*} [DecidableEq κ] [AddCommGroup W] [Module ℚ W]
    {Wdeg : κ → Submodule ℚ W} (hInt : DirectSum.IsInternal Wdeg)
    [DecidableEq W] (u : W) :
    u = ∑ d ∈ ((LinearEquiv.ofBijective (DirectSum.coeLinearMap Wdeg) hInt).symm u).support,
      (((LinearEquiv.ofBijective (DirectSum.coeLinearMap Wdeg) hInt).symm u d : Wdeg d) : W) := by
  let eW := LinearEquiv.ofBijective (DirectSum.coeLinearMap Wdeg) hInt
  conv_lhs => rw [← eW.apply_symm_apply u]
  change DirectSum.coeLinearMap Wdeg (eW.symm u) = _
  rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum]

private theorem monomial_one_smul_mem_graded {ι : Type*} {r : ℕ} (a : Fin r → (ι →₀ ℕ))
    {W : Type*} [AddCommGroup W] [Module ℚ W] [Module (MvPolynomial (Fin r) ℚ) W]
    (Wdeg : (ι →₀ ℕ) → Submodule ℚ W)
    (hHom : ∀ j e (w : W), w ∈ Wdeg e →
      (MvPolynomial.X j : MvPolynomial (Fin r) ℚ) • w ∈ Wdeg (e + a j))
    (c : Fin r →₀ ℕ) {b : ι →₀ ℕ} {u : W} (hu : u ∈ Wdeg b) :
    (MvPolynomial.monomial c (1 : ℚ)) • u ∈ Wdeg (b + ∑ j : Fin r, c j • a j) := by
  classical
  have hpow : ∀ (j : Fin r) (k : ℕ) {b' : ι →₀ ℕ} {v : W}, v ∈ Wdeg b' →
      ((MvPolynomial.X j : MvPolynomial (Fin r) ℚ) ^ k) • v ∈ Wdeg (b' + k • a j) := by
    intro j k
    induction k with
    | zero => intro _ _ hv; simpa using hv
    | succ k ih =>
      intro b' v hv; rw [pow_succ', mul_smul, succ_nsmul, ← add_assoc]; exact hHom j _ _ (ih hv)
  have hprod : ∀ t : Finset (Fin r),
      (∏ j ∈ t, (MvPolynomial.X j : MvPolynomial (Fin r) ℚ) ^ c j) • u ∈
        Wdeg (b + ∑ j ∈ t, c j • a j) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using hu
    | @insert j t hj ih =>
      rw [Finset.prod_insert hj, mul_smul, Finset.sum_insert hj, add_comm (c j • a j), ← add_assoc]
      exact hpow j (c j) ih
  have hmono : MvPolynomial.monomial c (1 : ℚ) =
      ∏ j : Fin r, (MvPolynomial.X j : MvPolynomial (Fin r) ℚ) ^ c j := by
    rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
    refine Finset.prod_subset (Finset.subset_univ c.support) fun j _ hj ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
  rw [hmono]; exact hprod Finset.univ

/-- Every homogeneous piece `Wdeg e` of a finitely generated `MvPolynomial (Fin r) ℚ`-module
graded by `ι →₀ ℕ` with nonzero variable degrees `a j ≠ 0` is finite-dimensional over `ℚ`. -/
theorem module_finite_gradedComponent {ι : Type*} [DecidableEq (ι →₀ ℕ)]
    {r : ℕ} (a : Fin r → (ι →₀ ℕ)) (ha : ∀ j, a j ≠ 0)
    {W : Type*} [AddCommGroup W] [Module ℚ W] [Module (MvPolynomial (Fin r) ℚ) W]
    [IsScalarTower ℚ (MvPolynomial (Fin r) ℚ) W] [Module.Finite (MvPolynomial (Fin r) ℚ) W]
    (Wdeg : (ι →₀ ℕ) → Submodule ℚ W) (hInt : DirectSum.IsInternal Wdeg)
    (hHom : ∀ j e (w : W), w ∈ Wdeg e →
      (MvPolynomial.X j : MvPolynomial (Fin r) ℚ) • w ∈ Wdeg (e + a j)) :
    ∀ e : ι →₀ ℕ, Module.Finite ℚ (Wdeg e) := by
  classical
  intro e
  let eW := LinearEquiv.ofBijective (DirectSum.coeLinearMap Wdeg) hInt
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := MvPolynomial (Fin r) ℚ) (M := W)
  let B : Finset (ι →₀ ℕ) := S.biUnion fun s ↦ (eW.symm s).support
  let u : W → (ι →₀ ℕ) → W := fun s b ↦ ((eW.symm s b : Wdeg b) : W)
  have htop_span :
      Submodule.span (MvPolynomial (Fin r) ℚ)
        ((S ×ˢ B).image (fun p ↦ u p.1 p.2) : Set W) = ⊤ := by
    rw [eq_top_iff, ← hS, Submodule.span_le]
    intro s hs
    have hs_eq : s = ∑ b ∈ B, u s b := by
      conv_lhs => rw [coe_symm_sum hInt s]
      refine Finset.sum_subset (Finset.subset_biUnion_of_mem (fun s ↦ (eW.symm s).support) hs) ?_
      intro b _ hb
      simp [DFinsupp.notMem_support_iff.mp hb]
    rw [hs_eq]
    exact sum_mem fun b hb ↦ Submodule.subset_span
      (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(s, b), Finset.mem_product.mpr ⟨hs, hb⟩, rfl⟩))
  let Ce : Finset (Fin r →₀ ℕ) :=
    (Finset.univ : Finset (Fin r → Fin (e.degree + 1))).image
      fun f ↦ Finsupp.equivFunOnFinite.symm (fun j ↦ (f j : ℕ))
  let proj : W →ₗ[ℚ] Wdeg e :=
    { toFun := fun v ↦ eW.symm v e
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun q v ↦ by rw [map_smul]; rfl }
  let gens : Finset (Wdeg e) :=
    ((S ×ˢ B) ×ˢ Ce).image fun q ↦ proj ((MvPolynomial.monomial q.2 (1 : ℚ)) • u q.1.1 q.1.2)
  have hfg : (⊤ : Submodule ℚ ↥(Wdeg e)).FG := ⟨gens, eq_top_iff.mpr fun w _ ↦ by
    have hw_top : (w : W) ∈ Submodule.span (MvPolynomial (Fin r) ℚ)
        ((S ×ˢ B).image (fun p ↦ u p.1 p.2) : Set W) := by
      rw [htop_span]; trivial
    obtain ⟨n, f, g, hsum⟩ := Submodule.mem_span_set'.mp hw_top
    have hproj_w : w = proj (w : W) := (hInt.ofBijective_coeLinearMap_of_mem w.2).symm
    rw [hproj_w, ← hsum, map_sum]
    refine sum_mem fun i _ ↦ ?_
    have hv_mem := (g i).2
    rw [Finset.mem_coe, Finset.mem_image] at hv_mem
    obtain ⟨⟨s, b⟩, hsb, hsb_eq⟩ := hv_mem
    have hfv : f i =
        ∑ c ∈ (f i).support, ((f i).coeff c) • MvPolynomial.monomial c (1 : ℚ) := by
      conv_lhs => rw [(f i).as_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    change proj (f i • ((g i : W))) ∈ Submodule.span ℚ (gens : Set (Wdeg e))
    rw [← hsb_eq, hfv, Finset.sum_smul, map_sum]
    refine sum_mem fun c _ ↦ ?_
    rw [smul_assoc, map_smul]
    refine Submodule.smul_mem _ _ ?_
    by_cases hdeg : b + ∑ j : Fin r, c j • a j = e
    · have hc_le : ∀ j : Fin r, c j ≤ e.degree := fun j ↦ by
        have hdeg_eq := congrArg Finsupp.degree hdeg
        simp only [map_add, map_sum, map_nsmul, smul_eq_mul] at hdeg_eq
        have haj_pos : 1 ≤ (a j).degree :=
          Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff (a j)).mp (ha j))
        have hterm := (Nat.le_mul_of_pos_right (c j) haj_pos).trans
          (Finset.single_le_sum (f := fun i : Fin r ↦ c i * (a i).degree)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
        omega
      have hc_mem : c ∈ Ce := Finset.mem_image.mpr
        ⟨fun j ↦ ⟨c j, Nat.lt_succ_of_le (hc_le j)⟩, Finset.mem_univ _, by ext j; simp⟩
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨((s, b), c), Finset.mem_product.mpr ⟨hsb, hc_mem⟩, rfl⟩))
    · have hzero : proj ((MvPolynomial.monomial c (1 : ℚ)) • u s b) = 0 :=
        hInt.ofBijective_coeLinearMap_of_mem_ne hdeg
          (monomial_one_smul_mem_graded a Wdeg hHom c (eW.symm s b).2)
      rw [hzero]
      exact zero_mem _⟩
  exact Module.Finite.of_fg_top hfg

private lemma mvPolynomial_decomp_last (r : ℕ) (p : MvPolynomial (Fin (r + 1)) ℚ) :
    ∃ q : MvPolynomial (Fin (r + 1)) ℚ,
      p = MvPolynomial.rename Fin.castSucc
        (MvPolynomial.aeval (Fin.snoc MvPolynomial.X 0) p) +
        MvPolynomial.X (Fin.last r) * q := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add p₁ p₂ hp₁ hp₂ =>
    obtain ⟨q₁, hq₁⟩ := hp₁; obtain ⟨q₂, hq₂⟩ := hp₂
    refine ⟨q₁ + q₂, ?_⟩
    rw [map_add, map_add]
    conv_lhs => rw [hq₁, hq₂]
    ring
  | mul_X p j hp =>
    obtain ⟨q, hq⟩ := hp
    cases j using Fin.lastCases with
    | cast i =>
      refine ⟨MvPolynomial.X (Fin.castSucc i) * q, ?_⟩
      conv_lhs => rw [hq]
      simp only [map_mul, MvPolynomial.aeval_X, Fin.snoc_castSucc, MvPolynomial.rename_X]; ring
    | last => exact ⟨p, by simp [mul_comm]⟩

private lemma module_finite_compHom_of_X_last_smul_eq_zero {r : ℕ}
    {N : Type*} [AddCommGroup N] [Module (MvPolynomial (Fin (r + 1)) ℚ) N]
    [Module.Finite (MvPolynomial (Fin (r + 1)) ℚ) N]
    (hX : ∀ x : N, (MvPolynomial.X (Fin.last r) : MvPolynomial (Fin (r + 1)) ℚ) • x = 0) :
    @Module.Finite (MvPolynomial (Fin r) ℚ) N _ _
      (Module.compHom N (MvPolynomial.rename (Fin.castSucc : Fin r → Fin (r + 1))).toRingHom) := by
  let instN : Module (MvPolynomial (Fin r) ℚ) N :=
    Module.compHom N (MvPolynomial.rename (Fin.castSucc : Fin r → Fin (r + 1))).toRingHom
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := MvPolynomial (Fin (r + 1)) ℚ) (M := N)
  have hfg : @Submodule.FG (MvPolynomial (Fin r) ℚ) N _ _ instN ⊤ := ⟨S, eq_top_iff.mpr fun x _ ↦ by
    have hx : x ∈ Submodule.span (MvPolynomial (Fin (r + 1)) ℚ) (S : Set N) := by
      rw [hS]; trivial
    obtain ⟨n, f, g, hsum⟩ := Submodule.mem_span_set'.mp hx
    rw [← hsum]
    refine sum_mem fun i _ ↦ ?_
    obtain ⟨q, hq⟩ := mvPolynomial_decomp_last r (f i)
    have hsmul : (f i) • (g i : N) =
        @HSMul.hSMul (MvPolynomial (Fin r) ℚ) N N (@instHSMul _ _ instN.toSMul)
          (MvPolynomial.aeval (Fin.snoc MvPolynomial.X 0) (f i)) (g i : N) := by
      conv_lhs => rw [hq]
      rw [add_smul, mul_smul, hX (q • (g i : N)), add_zero]
      rfl
    rw [hsmul]
    exact @Submodule.smul_mem _ _ _ _ instN _ _ _ (Submodule.subset_span (g i).2)⟩
  exact @Module.Finite.of_fg_top _ _ _ _ instN hfg

private lemma range_lsmul_X_last_deg {ι : Type*} [DecidableEq (ι →₀ ℕ)] (a₀ : ι →₀ ℕ)
    {W : Type*} [AddCommGroup W] [Module ℚ W]
    (Wdeg : (ι →₀ ℕ) → Submodule ℚ W) (hInt : DirectSum.IsInternal Wdeg)
    (φ : W →ₗ[ℚ] W) (hφ_deg : ∀ d (u : W), u ∈ Wdeg d → φ u ∈ Wdeg (d + a₀))
    {e : ι →₀ ℕ} {w : W} (hw : w ∈ Wdeg e) {u : W} (hu : φ u = w) :
    (¬ a₀ ≤ e → w = 0) ∧ (a₀ ≤ e → ∃ v ∈ Wdeg (e - a₀), φ v = w) := by
  classical
  let eW := LinearEquiv.ofBijective (DirectSum.coeLinearMap Wdeg) hInt
  let xu := eW.symm u
  have heval : eW.symm w e = ∑ d ∈ xu.support, eW.symm (φ ((xu d : Wdeg d) : W)) e := by
    rw [← hu]; conv_lhs => rw [coe_symm_sum hInt u]
    rw [map_sum, map_sum]
    change (DFinsupp.evalAddMonoidHom e) (∑ d ∈ xu.support, eW.symm (φ ((xu d : Wdeg d) : W))) = _
    rw [map_sum]
    rfl
  rw [hInt.ofBijective_coeLinearMap_of_mem hw] at heval
  constructor
  · intro hna
    have hzero : ∑ d ∈ xu.support, eW.symm (φ ((xu d : Wdeg d) : W)) e = 0 :=
      Finset.sum_eq_zero fun d _ ↦ hInt.ofBijective_coeLinearMap_of_mem_ne
        (fun h ↦ hna (by rw [← h]; exact le_add_self)) (hφ_deg d _ (xu d).2)
    exact congrArg Subtype.val (heval.trans hzero)
  · intro hle
    let d₀ := e - a₀
    have hd₀ : d₀ + a₀ = e := tsub_add_cancel_of_le hle
    refine ⟨((xu d₀ : Wdeg d₀) : W), (xu d₀).2, ?_⟩
    by_cases hd_supp : d₀ ∈ xu.support
    · have hsum : ∑ d ∈ xu.support, eW.symm (φ ((xu d : Wdeg d) : W)) e =
          ⟨φ ((xu d₀ : Wdeg d₀) : W), hd₀ ▸ hφ_deg d₀ _ (xu d₀).2⟩ := by
        rw [Finset.sum_eq_single d₀]
        · exact hInt.ofBijective_coeLinearMap_of_mem (hd₀ ▸ hφ_deg d₀ _ (xu d₀).2)
        · intro d _ hdd₀
          exact hInt.ofBijective_coeLinearMap_of_mem_ne
            (fun h ↦ hdd₀ (add_right_cancel (h.trans hd₀.symm))) (hφ_deg d _ (xu d).2)
        · exact fun hne ↦ (hne hd_supp).elim
      exact (congrArg Subtype.val (heval.trans hsum)).symm
    · have hx0 : ((xu d₀ : Wdeg d₀) : W) = 0 := by
        rw [DFinsupp.notMem_support_iff.mp hd_supp, ZeroMemClass.coe_zero]
      have hsum : ∑ d ∈ xu.support, eW.symm (φ ((xu d : Wdeg d) : W)) e = 0 :=
        Finset.sum_eq_zero fun d hd ↦ hInt.ofBijective_coeLinearMap_of_mem_ne
          (fun h ↦ hd_supp ((add_right_cancel (h.trans hd₀.symm)) ▸ hd)) (hφ_deg d _ (xu d).2)
      rw [hx0, map_zero]
      exact (congrArg Subtype.val (heval.trans hsum)).symm

private lemma ker_lsmul_X_last_isInternal {ι : Type*} [DecidableEq (ι →₀ ℕ)] {r : ℕ}
    (a₀ : ι →₀ ℕ)
    {W : Type*} [AddCommGroup W] [Module ℚ W] [Module (MvPolynomial (Fin (r + 1)) ℚ) W]
    [IsScalarTower ℚ (MvPolynomial (Fin (r + 1)) ℚ) W]
    (Wdeg : (ι →₀ ℕ) → Submodule ℚ W) (hInt : DirectSum.IsInternal Wdeg)
    (φ : W →ₗ[MvPolynomial (Fin (r + 1)) ℚ] W)
    (hφ_deg : ∀ d (u : W), u ∈ Wdeg d → φ u ∈ Wdeg (d + a₀)) :
    DirectSum.IsInternal (fun e ↦ (Wdeg e).comap
      ({ toFun := Subtype.val
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : ↥(LinearMap.ker φ) →ₗ[ℚ] W)) := by
  classical
  let K := LinearMap.ker φ
  let Ksub : ↥K →ₗ[ℚ] W :=
    { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let Kdeg : (ι →₀ ℕ) → Submodule ℚ ↥K := fun e ↦ (Wdeg e).comap Ksub
  let eW := LinearEquiv.ofBijective (DirectSum.coeLinearMap Wdeg) hInt
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, ?_⟩
  · rw [iSupIndep_def]
    intro e
    rw [Submodule.disjoint_def]
    intro k hk1 hk2
    have hW1 : (k : W) ∈ Wdeg e := hk1
    have hW2 : (k : W) ∈ ⨆ e' ≠ e, Wdeg e' := by
      have hle : (⨆ e' ≠ e, Kdeg e').map Ksub ≤ ⨆ e' ≠ e, Wdeg e' := by
        rw [Submodule.map_iSup]
        refine iSup_le fun e' ↦ ?_
        rw [Submodule.map_iSup]
        refine iSup_le fun he' ↦ le_iSup₂_of_le e' he' (Submodule.map_comap_le _ _)
      exact hle (Submodule.mem_map_of_mem hk2)
    have hdisj := (iSupIndep_def.mp hInt.submodule_iSupIndep) e
    exact Subtype.ext (Submodule.disjoint_def.mp hdisj (k : W) hW1 hW2)
  · rw [eq_top_iff]
    intro k _
    let x := eW.symm (k : W)
    have hcomp_ker : ∀ e, ((x e : Wdeg e) : W) ∈ K := by
      intro e
      change φ ((x e : Wdeg e) : W) = 0
      have hφ_sum : ∑ d ∈ x.support, φ ((x d : Wdeg d) : W) = 0 := by
        rw [← map_sum, ← coe_symm_sum hInt (k : W)]
        exact k.2
      have heval : eW.symm (∑ d ∈ x.support, φ ((x d : Wdeg d) : W)) (e + a₀) = 0 := by
        rw [hφ_sum, map_zero, DFinsupp.zero_apply]
      rw [map_sum] at heval
      change (DFinsupp.evalAddMonoidHom (e + a₀))
        (∑ d ∈ x.support, eW.symm (φ ((x d : Wdeg d) : W))) = 0 at heval
      rw [map_sum] at heval
      by_cases he' : e ∈ x.support
      · change ∑ d ∈ x.support, eW.symm (φ ((x d : Wdeg d) : W)) (e + a₀) = 0 at heval
        rw [Finset.sum_eq_single e
          (fun d _ hde ↦ hInt.ofBijective_coeLinearMap_of_mem_ne
            (fun h ↦ hde (add_right_cancel h)) (hφ_deg d _ (x d).2))
          (fun hne ↦ (hne he').elim),
          hInt.ofBijective_coeLinearMap_of_mem (hφ_deg e _ (x e).2)] at heval
        exact congrArg Subtype.val heval
      · rw [DFinsupp.notMem_support_iff.mp he', ZeroMemClass.coe_zero, map_zero]
    have hk_eq : k = ∑ e ∈ x.support, ⟨((x e : Wdeg e) : W), hcomp_ker e⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      exact coe_symm_sum hInt (k : W)
    rw [hk_eq]
    exact sum_mem fun e _ ↦ Submodule.mem_iSup_of_mem e (x e).2

private lemma coker_lsmul_X_last_isInternal {ι : Type*} [DecidableEq (ι →₀ ℕ)] {r : ℕ}
    (a₀ : ι →₀ ℕ)
    {W : Type*} [AddCommGroup W] [Module ℚ W] [Module (MvPolynomial (Fin (r + 1)) ℚ) W]
    [IsScalarTower ℚ (MvPolynomial (Fin (r + 1)) ℚ) W]
    (Wdeg : (ι →₀ ℕ) → Submodule ℚ W) (hInt : DirectSum.IsInternal Wdeg)
    (φ : W →ₗ[MvPolynomial (Fin (r + 1)) ℚ] W)
    (hφ_deg : ∀ d (u : W), u ∈ Wdeg d → φ u ∈ Wdeg (d + a₀)) :
    DirectSum.IsInternal (fun e ↦ (Wdeg e).map
      ((LinearMap.range φ).mkQ.restrictScalars ℚ)) := by
  classical
  let Rng := LinearMap.range φ
  let π : W →ₗ[ℚ] W ⧸ Rng := Rng.mkQ.restrictScalars ℚ
  let Cdeg : (ι →₀ ℕ) → Submodule ℚ (W ⧸ Rng) := fun e ↦ (Wdeg e).map π
  let eW := LinearEquiv.ofBijective (DirectSum.coeLinearMap Wdeg) hInt
  refine ⟨?_, ?_⟩
  · intro x₁ x₂ hx
    rw [← sub_eq_zero] at hx ⊢
    change DirectSum.coeLinearMap Cdeg x₁ - DirectSum.coeLinearMap Cdeg x₂ = 0 at hx
    rw [← map_sub] at hx
    have hzero : ∀ x : ⨁ e, Cdeg e, DirectSum.coeLinearMap Cdeg x = 0 → x = 0 := by
      intro x hx0
      rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum] at hx0
      have hlift : ∀ e, ∃ w : W, w ∈ Wdeg e ∧ π w = ((x e : Cdeg e) : W ⧸ Rng) :=
        fun e ↦ Submodule.mem_map.mp (x e).2
      choose w hw_mem hw_pi using hlift
      have hπ_sum : Rng.mkQ (∑ e ∈ x.support, w e) = 0 := by
        change π (∑ e ∈ x.support, w e) = 0; rw [map_sum]; simpa [hw_pi] using hx0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hπ_sum
      obtain ⟨u, hu⟩ := hπ_sum
      ext e; change ((x e : Cdeg e) : W ⧸ Rng) = 0
      by_cases he_supp : e ∈ x.support
      · rw [← hw_pi e]; change Rng.mkQ (w e) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        have hLHS : eW.symm (∑ e' ∈ x.support, w e') e = ⟨w e, hw_mem e⟩ := by
          rw [map_sum]
          change (DFinsupp.evalAddMonoidHom e) (∑ e' ∈ x.support, eW.symm (w e')) = _
          rw [map_sum]
          change ∑ e' ∈ x.support, eW.symm (w e') e = _
          rw [Finset.sum_eq_single e
            (fun e' _ he' ↦ hInt.ofBijective_coeLinearMap_of_mem_ne he' (hw_mem e'))
            (fun hne ↦ (hne he_supp).elim)]
          exact hInt.ofBijective_coeLinearMap_of_mem (hw_mem e)
        have hwe_eq : w e = ((eW.symm (φ u) e : Wdeg e) : W) := by
          have h := congrArg (fun f : ⨁ b, Wdeg b ↦ ((f e : Wdeg e) : W)) (congrArg eW.symm hu.symm)
          rwa [hLHS] at h
        rw [hwe_eq]
        let xu := eW.symm u
        have hφu : eW.symm (φ u) e = ∑ d ∈ xu.support, eW.symm (φ ((xu d : Wdeg d) : W)) e := by
          conv_lhs => rw [coe_symm_sum hInt u]
          rw [map_sum, map_sum]
          change (DFinsupp.evalAddMonoidHom e)
            (∑ d ∈ xu.support, eW.symm (φ ((xu d : Wdeg d) : W))) = _
          rw [map_sum]; rfl
        rw [hφu, Submodule.coe_sum]
        refine sum_mem fun d _ ↦ ?_
        by_cases hd : d + a₀ = e
        · rw [hInt.ofBijective_coeLinearMap_of_mem (hd ▸ hφ_deg d _ (xu d).2)]; exact ⟨_, rfl⟩
        · rw [hInt.ofBijective_coeLinearMap_of_mem_ne hd (hφ_deg d _ (xu d).2),
            ZeroMemClass.coe_zero]
          exact zero_mem Rng
      · rw [DFinsupp.notMem_support_iff.mp he_supp]; rfl
    exact hzero (x₁ - x₂) hx
  · intro c
    obtain ⟨w, rfl⟩ := Rng.mkQ_surjective c
    let xw := eW.symm w
    refine ⟨∑ e ∈ xw.support, DirectSum.lof ℚ (ι →₀ ℕ) (fun e ↦ Cdeg e) e
      ⟨π ((xw e : Wdeg e) : W), Submodule.mem_map_of_mem (xw e).2⟩, ?_⟩
    change DirectSum.coeLinearMap Cdeg _ = Rng.mkQ w
    simp only [map_sum, DirectSum.coeLinearMap_lof]
    rw [← map_sum, ← coe_symm_sum hInt w]; rfl

private lemma finrank_deg_eq_coker_of_not_le {ι : Type*} [DecidableEq (ι →₀ ℕ)] {r : ℕ}
    (a₀ : ι →₀ ℕ)
    {W : Type*} [AddCommGroup W] [Module ℚ W] [Module (MvPolynomial (Fin (r + 1)) ℚ) W]
    [IsScalarTower ℚ (MvPolynomial (Fin (r + 1)) ℚ) W]
    (Wdeg : (ι →₀ ℕ) → Submodule ℚ W) (hInt : DirectSum.IsInternal Wdeg)
    (φ : W →ₗ[MvPolynomial (Fin (r + 1)) ℚ] W)
    (hφ_deg : ∀ d (u : W), u ∈ Wdeg d → φ u ∈ Wdeg (d + a₀))
    {e : ι →₀ ℕ} (hna : ¬ a₀ ≤ e) :
    Module.finrank ℚ (Wdeg e) =
      Module.finrank ℚ ((Wdeg e).map ((LinearMap.range φ).mkQ.restrictScalars ℚ)) := by
  let Rng := LinearMap.range φ
  let π : W →ₗ[ℚ] W ⧸ Rng := Rng.mkQ.restrictScalars ℚ
  let πe : Wdeg e →ₗ[ℚ] (Wdeg e).map π :=
    (π.domRestrict (Wdeg e)).codRestrict ((Wdeg e).map π) fun w ↦ Submodule.mem_map_of_mem w.2
  have hbij : Function.Bijective πe := by
    refine ⟨fun w₁ w₂ h ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
    · rw [← sub_eq_zero] at h ⊢
      have hker : Rng.mkQ (w₁ - w₂ : W) = 0 := congrArg Subtype.val h
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hker
      obtain ⟨u, hu⟩ := hker
      exact Subtype.ext ((range_lsmul_X_last_deg a₀ Wdeg hInt (φ.restrictScalars ℚ) hφ_deg
        (sub_mem w₁.2 w₂.2) hu).1 hna)
    · obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hc
      exact ⟨⟨w, hw⟩, rfl⟩
  exact (LinearEquiv.ofBijective πe hbij).finrank_eq

private lemma finrank_deg_add_ker_eq_of_le {ι : Type*} [DecidableEq (ι →₀ ℕ)] {r : ℕ}
    (a₀ : ι →₀ ℕ)
    {W : Type*} [AddCommGroup W] [Module ℚ W] [Module (MvPolynomial (Fin (r + 1)) ℚ) W]
    [IsScalarTower ℚ (MvPolynomial (Fin (r + 1)) ℚ) W]
    (Wdeg : (ι →₀ ℕ) → Submodule ℚ W) (hInt : DirectSum.IsInternal Wdeg)
    (hfinW : ∀ e, Module.Finite ℚ (Wdeg e))
    (φ : W →ₗ[MvPolynomial (Fin (r + 1)) ℚ] W)
    (hφ_deg : ∀ d (u : W), u ∈ Wdeg d → φ u ∈ Wdeg (d + a₀))
    {e : ι →₀ ℕ} (hle : a₀ ≤ e) :
    Module.finrank ℚ (Wdeg e) +
        Module.finrank ℚ ((Wdeg (e - a₀)).comap
          ({ toFun := Subtype.val
             map_add' := fun _ _ ↦ rfl
             map_smul' := fun _ _ ↦ rfl } : ↥(LinearMap.ker φ) →ₗ[ℚ] W)) =
      Module.finrank ℚ (Wdeg (e - a₀)) +
        Module.finrank ℚ ((Wdeg e).map ((LinearMap.range φ).mkQ.restrictScalars ℚ)) := by
  have hd : (e - a₀) + a₀ = e := tsub_add_cancel_of_le hle
  let π : W →ₗ[ℚ] W ⧸ LinearMap.range φ := (LinearMap.range φ).mkQ.restrictScalars ℚ
  let φd : Wdeg (e - a₀) →ₗ[ℚ] Wdeg e :=
    { toFun := fun u ↦ ⟨φ u.1, by
        have hmem := hφ_deg (e - a₀) u.1 u.2
        rwa [hd] at hmem⟩
      map_add' := fun u₁ u₂ ↦ Subtype.ext (map_add φ u₁.1 u₂.1)
      map_smul' := fun q u ↦ Subtype.ext (φ.map_smul_of_tower q u.1) }
  let πe : Wdeg e →ₗ[ℚ] (Wdeg e).map π :=
    (π.domRestrict (Wdeg e)).codRestrict ((Wdeg e).map π) fun w ↦ Submodule.mem_map_of_mem w.2
  have hπe_range : LinearMap.range πe = ⊤ := LinearMap.range_eq_top.mpr fun ⟨_, hc⟩ ↦ by
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hc; exact ⟨⟨w, hw⟩, rfl⟩
  have hker_eq : LinearMap.range φd = LinearMap.ker πe := by
    ext ⟨w, hw⟩
    simp only [LinearMap.mem_range, LinearMap.mem_ker, Subtype.ext_iff]
    constructor
    · rintro ⟨u, hu⟩
      change (LinearMap.range φ).mkQ w = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← hu]; exact ⟨u.1, rfl⟩
    · intro hmk
      change (LinearMap.range φ).mkQ w = 0 at hmk
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmk
      obtain ⟨u, hu⟩ := hmk
      obtain ⟨v, hv, hφv⟩ := (range_lsmul_X_last_deg a₀ Wdeg hInt (φ.restrictScalars ℚ) hφ_deg
        hw hu).2 hle
      exact ⟨⟨v, hv⟩, hφv⟩
  let eKer : (Wdeg (e - a₀)).comap
      ({ toFun := Subtype.val
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : ↥(LinearMap.ker φ) →ₗ[ℚ] W) ≃ₗ[ℚ] LinearMap.ker φd :=
    { toFun := fun ⟨⟨k, hk⟩, hkd⟩ ↦ ⟨⟨k, hkd⟩, Subtype.ext hk⟩
      invFun := fun ⟨⟨k, hkd⟩, hk⟩ ↦ ⟨⟨k, congrArg Subtype.val hk⟩, hkd⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hfin_d : Module.Finite ℚ (Wdeg (e - a₀)) := hfinW (e - a₀)
  have hfin_e : Module.Finite ℚ (Wdeg e) := hfinW e
  have h1 : Module.finrank ℚ (LinearMap.range φd) + Module.finrank ℚ (LinearMap.ker φd) =
      Module.finrank ℚ (Wdeg (e - a₀)) := by
    rw [← φd.quotKerEquivRange.finrank_eq]; exact (LinearMap.ker φd).finrank_quotient_add_finrank
  have h2 : Module.finrank ℚ (LinearMap.range πe) + Module.finrank ℚ (LinearMap.ker πe) =
      Module.finrank ℚ (Wdeg e) := by
    rw [← πe.quotKerEquivRange.finrank_eq]; exact (LinearMap.ker πe).finrank_quotient_add_finrank
  rw [hπe_range, finrank_top, ← hker_eq] at h2
  dsimp only [π] at h2
  rw [← eKer.finrank_eq] at h1
  omega

private theorem hilbert_serre_base {ι : Type*} [DecidableEq (ι →₀ ℕ)]
    (a : Fin 0 → (ι →₀ ℕ))
    {W : Type*} [AddCommGroup W] [Module ℚ W] [Module (MvPolynomial (Fin 0) ℚ) W]
    [IsScalarTower ℚ (MvPolynomial (Fin 0) ℚ) W]
    [Module.Finite (MvPolynomial (Fin 0) ℚ) W]
    (Wdeg : (ι →₀ ℕ) → Submodule ℚ W) (hInt : DirectSum.IsInternal Wdeg) :
    ∃ P : MvPolynomial ι ℚ,
      ((∏ j : Fin 0, (1 - MvPolynomial.monomial (a j) (1 : ℚ)) :
          MvPolynomial ι ℚ) : MvPowerSeries ι ℚ) *
        directSumHilbertSeries Wdeg =
      (P : MvPowerSeries ι ℚ) := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := MvPolynomial (Fin 0) ℚ) (M := W)
  have hspanQ : Submodule.span ℚ (S : Set W) = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hw : w ∈ Submodule.span (MvPolynomial (Fin 0) ℚ) (S : Set W) := by rw [hS]; trivial
    obtain ⟨n, f, g, hsum⟩ := Submodule.mem_span_set'.mp hw
    rw [← hsum]
    refine sum_mem fun i _ ↦ ?_
    have hp : f i = MvPolynomial.C ((f i).coeff 0) := by
      ext d; rw [Subsingleton.elim d 0]; simp
    have hsmul : (f i) • (g i : W) = ((f i).coeff 0) • (g i : W) := by
      conv_lhs => rw [hp]; rw [← MvPolynomial.algebraMap_eq, algebraMap_smul]
    rw [hsmul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (g i).2)
  let eW := LinearEquiv.ofBijective (DirectSum.coeLinearMap Wdeg) hInt
  let E : Finset (ι →₀ ℕ) := S.biUnion fun s ↦ (eW.symm s).support
  have hvanish : ∀ e ∉ E, Module.finrank ℚ (Wdeg e) = 0 := by
    intro e he
    have hbot : Wdeg e = ⊥ := by
      rw [eq_bot_iff]
      intro w hw
      have hwQ : w ∈ Submodule.span ℚ (S : Set W) := by rw [hspanQ]; trivial
      obtain ⟨n, f, g, hsum⟩ := Submodule.mem_span_set'.mp hwQ
      have heval : eW.symm w e = 0 := by
        rw [← hsum, map_sum]
        change (DFinsupp.evalAddMonoidHom e) (∑ i : Fin n, eW.symm (f i • (g i : W))) = 0
        rw [map_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        change eW.symm (f i • (g i : W)) e = 0
        rw [map_smul, DFinsupp.smul_apply, DFinsupp.notMem_support_iff.mp fun hm ↦
          he (Finset.mem_biUnion.mpr ⟨(g i).1, (g i).2, hm⟩), smul_zero]
      rw [hInt.ofBijective_coeLinearMap_of_mem hw] at heval
      exact congrArg Subtype.val heval
    rw [hbot]; exact finrank_bot ℚ W
  refine ⟨∑ e ∈ E, MvPolynomial.monomial e (Module.finrank ℚ (Wdeg e) : ℚ), ?_⟩
  ext e
  rw [Fin.prod_univ_zero, MvPolynomial.coe_one, one_mul, coeff_directSumHilbertSeries,
    MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
  by_cases he : e ∈ E
  · rw [Finset.sum_eq_single e (fun b _ hbe ↦ by simp [MvPolynomial.coeff_monomial, hbe])
      (fun hne ↦ (hne he).elim)]; simp
  · rw [hvanish e he, Nat.cast_zero]
    exact (Finset.sum_eq_zero fun b hb ↦ by
      simp [MvPolynomial.coeff_monomial, show b ≠ e from fun h ↦ he (h ▸ hb)]).symm

section HilbertSerreStep

universe u_W

private theorem hilbert_serre_step {ι : Type*} [DecidableEq (ι →₀ ℕ)] {r : ℕ}
    (ih : ∀ (a : Fin r → (ι →₀ ℕ)), (∀ j, a j ≠ 0) →
      ∀ {W : Type u_W} [AddCommGroup W] [Module ℚ W] [Module (MvPolynomial (Fin r) ℚ) W]
        [IsScalarTower ℚ (MvPolynomial (Fin r) ℚ) W]
        [Module.Finite (MvPolynomial (Fin r) ℚ) W]
        (Wdeg : (ι →₀ ℕ) → Submodule ℚ W),
        DirectSum.IsInternal Wdeg →
        (∀ j e (w : W), w ∈ Wdeg e →
          (MvPolynomial.X j : MvPolynomial (Fin r) ℚ) • w ∈ Wdeg (e + a j)) →
        ∃ P : MvPolynomial ι ℚ,
          ((∏ j : Fin r, (1 - MvPolynomial.monomial (a j) (1 : ℚ)) :
              MvPolynomial ι ℚ) : MvPowerSeries ι ℚ) *
            directSumHilbertSeries Wdeg =
          (P : MvPowerSeries ι ℚ))
    (a : Fin (r + 1) → (ι →₀ ℕ)) (ha : ∀ j, a j ≠ 0)
    {W : Type u_W} [AddCommGroup W] [Module ℚ W] [Module (MvPolynomial (Fin (r + 1)) ℚ) W]
    [IsScalarTower ℚ (MvPolynomial (Fin (r + 1)) ℚ) W]
    [Module.Finite (MvPolynomial (Fin (r + 1)) ℚ) W]
    (Wdeg : (ι →₀ ℕ) → Submodule ℚ W) (hInt : DirectSum.IsInternal Wdeg)
    (hHom : ∀ j e (w : W), w ∈ Wdeg e →
      (MvPolynomial.X j : MvPolynomial (Fin (r + 1)) ℚ) • w ∈ Wdeg (e + a j)) :
    ∃ P : MvPolynomial ι ℚ,
      ((∏ j : Fin (r + 1), (1 - MvPolynomial.monomial (a j) (1 : ℚ)) :
          MvPolynomial ι ℚ) : MvPowerSeries ι ℚ) *
        directSumHilbertSeries Wdeg =
      (P : MvPowerSeries ι ℚ) := by
  classical
  have hfinW : ∀ e, Module.Finite ℚ (Wdeg e) :=
    module_finite_gradedComponent a ha Wdeg hInt hHom
  let a₀ : ι →₀ ℕ := a (Fin.last r)
  let a' : Fin r → (ι →₀ ℕ) := fun j ↦ a j.castSucc
  have ha' : ∀ j, a' j ≠ 0 := fun j ↦ ha j.castSucc
  let φ : W →ₗ[MvPolynomial (Fin (r + 1)) ℚ] W :=
    { toFun := fun w ↦ (MvPolynomial.X (Fin.last r) : MvPolynomial (Fin (r + 1)) ℚ) • w
      map_add' := fun w₁ w₂ ↦ smul_add _ w₁ w₂
      map_smul' := fun p w ↦ by simp only [RingHom.id_apply, smul_smul, mul_comm] }
  have hφ_deg : ∀ d (u : W), u ∈ Wdeg d → φ u ∈ Wdeg (d + a₀) :=
    fun d u hu ↦ hHom (Fin.last r) d u hu
  let K := LinearMap.ker φ
  let Rng := LinearMap.range φ
  let C := W ⧸ Rng
  let Ksub : ↥K →ₗ[ℚ] W :=
    { toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let Kdeg : (ι →₀ ℕ) → Submodule ℚ ↥K := fun e ↦ (Wdeg e).comap Ksub
  let Cdeg : (ι →₀ ℕ) → Submodule ℚ C := fun e ↦ (Wdeg e).map (Rng.mkQ.restrictScalars ℚ)
  have hNoeth : IsNoetherian (MvPolynomial (Fin (r + 1)) ℚ) W := inferInstance
  have hK_fg : Module.Finite (MvPolynomial (Fin (r + 1)) ℚ) ↥K :=
    Module.Finite.of_fg (IsNoetherian.noetherian K)
  have hC_fg : Module.Finite (MvPolynomial (Fin (r + 1)) ℚ) C :=
    Module.Finite.quotient (MvPolynomial (Fin (r + 1)) ℚ) Rng
  let incl : MvPolynomial (Fin r) ℚ →+* MvPolynomial (Fin (r + 1)) ℚ :=
    (MvPolynomial.rename (R := ℚ) Fin.castSucc).toRingHom
  let instModK : Module (MvPolynomial (Fin r) ℚ) ↥K := Module.compHom ↥K incl
  let instModC : Module (MvPolynomial (Fin r) ℚ) C := Module.compHom C incl
  have instTowerK : @IsScalarTower ℚ (MvPolynomial (Fin r) ℚ) ↥K _ instModK.toSMul _ :=
    ⟨fun q p k ↦ Subtype.ext (by
      change (MvPolynomial.rename Fin.castSucc (q • p)) • (k : W) =
        q • ((MvPolynomial.rename Fin.castSucc p) • (k : W))
      rw [map_smul, smul_assoc])⟩
  have instTowerC : @IsScalarTower ℚ (MvPolynomial (Fin r) ℚ) C _ instModC.toSMul _ :=
    ⟨fun q p c ↦ by
      change (MvPolynomial.rename Fin.castSucc (q • p)) • c =
        q • ((MvPolynomial.rename Fin.castSucc p) • c)
      rw [map_smul, smul_assoc]⟩
  have hK_fin_r : @Module.Finite (MvPolynomial (Fin r) ℚ) ↥K _ _ instModK :=
    module_finite_compHom_of_X_last_smul_eq_zero (N := ↥K) fun k ↦ Subtype.ext k.2
  have hC_fin_r : @Module.Finite (MvPolynomial (Fin r) ℚ) C _ _ instModC :=
    module_finite_compHom_of_X_last_smul_eq_zero (N := C) fun c ↦ by
      obtain ⟨w, rfl⟩ := Rng.mkQ_surjective c; change Rng.mkQ (φ w) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact ⟨w, rfl⟩
  have hK_hom : ∀ j e (k : ↥K), k ∈ Kdeg e →
      @HSMul.hSMul (MvPolynomial (Fin r) ℚ) ↥K ↥K (@instHSMul _ _ instModK.toSMul)
        (MvPolynomial.X j) k ∈ Kdeg (e + a' j) := fun j e k hk ↦ by
    change (MvPolynomial.rename Fin.castSucc (MvPolynomial.X j : MvPolynomial (Fin r) ℚ)) •
      (k : W) ∈ Wdeg (e + a j.castSucc)
    rw [MvPolynomial.rename_X]; exact hHom j.castSucc e (k : W) hk
  have hC_hom : ∀ j e (c : C), c ∈ Cdeg e →
      @HSMul.hSMul (MvPolynomial (Fin r) ℚ) C C (@instHSMul _ _ instModC.toSMul)
        (MvPolynomial.X j) c ∈ Cdeg (e + a' j) := fun j e c hc ↦ by
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hc
    refine ⟨(MvPolynomial.X j.castSucc : MvPolynomial (Fin (r + 1)) ℚ) • w,
      hHom j.castSucc e w hw, ?_⟩
    change Rng.mkQ ((MvPolynomial.X j.castSucc : MvPolynomial (Fin (r + 1)) ℚ) • w) =
      (MvPolynomial.rename Fin.castSucc (MvPolynomial.X j : MvPolynomial (Fin r) ℚ)) • Rng.mkQ w
    rw [MvPolynomial.rename_X]; rfl
  obtain ⟨PK, hPK⟩ := @ih a' ha' ↥K _ _ instModK instTowerK hK_fin_r Kdeg
    (ker_lsmul_X_last_isInternal a₀ Wdeg hInt φ hφ_deg) hK_hom
  obtain ⟨PC, hPC⟩ := @ih a' ha' C _ _ instModC instTowerC hC_fin_r Cdeg
    (coker_lsmul_X_last_isInternal a₀ Wdeg hInt φ hφ_deg) hC_hom
  have hrel :
      ((1 - MvPolynomial.monomial a₀ (1 : ℚ) : MvPolynomial ι ℚ) : MvPowerSeries ι ℚ) *
          directSumHilbertSeries Wdeg =
        directSumHilbertSeries Cdeg -
          ((MvPolynomial.monomial a₀ (1 : ℚ) : MvPolynomial ι ℚ) : MvPowerSeries ι ℚ) *
            directSumHilbertSeries Kdeg := by
    ext e
    have hcoe_sub :
        ((1 - MvPolynomial.monomial a₀ (1 : ℚ) : MvPolynomial ι ℚ) : MvPowerSeries ι ℚ) =
          1 - MvPowerSeries.monomial a₀ (1 : ℚ) := by
      rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_one,
        MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_monomial]
    rw [hcoe_sub, sub_mul, one_mul, map_sub, map_sub, MvPolynomial.coe_monomial,
      coeff_monomial_mul, coeff_monomial_mul, one_mul, one_mul,
      coeff_directSumHilbertSeries, coeff_directSumHilbertSeries]
    by_cases hle : a₀ ≤ e
    · simp only [hle, ↓reduceIte, coeff_directSumHilbertSeries]
      have hq : (Module.finrank ℚ (Wdeg e) : ℚ) + (Module.finrank ℚ (Kdeg (e - a₀)) : ℚ) =
          (Module.finrank ℚ (Wdeg (e - a₀)) : ℚ) + (Module.finrank ℚ (Cdeg e) : ℚ) := by
        exact_mod_cast finrank_deg_add_ker_eq_of_le a₀ Wdeg hInt hfinW φ hφ_deg hle
      linarith
    · simp only [hle, ↓reduceIte, coeff_directSumHilbertSeries, sub_zero]
      exact_mod_cast finrank_deg_eq_coker_of_not_le a₀ Wdeg hInt φ hφ_deg hle
  refine ⟨PC - MvPolynomial.monomial a₀ (1 : ℚ) * PK, ?_⟩
  rw [Fin.prod_univ_castSucc, MvPolynomial.coe_mul, mul_assoc, hrel, mul_sub, hPC]
  calc
    (PC : MvPowerSeries ι ℚ) -
      ((∏ j : Fin r, (1 - MvPolynomial.monomial (a' j) (1 : ℚ)) : MvPolynomial ι ℚ) :
          MvPowerSeries ι ℚ) *
        (((MvPolynomial.monomial a₀ (1 : ℚ) : MvPolynomial ι ℚ) : MvPowerSeries ι ℚ) *
          directSumHilbertSeries Kdeg)
      = (PC : MvPowerSeries ι ℚ) -
          ((MvPolynomial.monomial a₀ (1 : ℚ) : MvPolynomial ι ℚ) : MvPowerSeries ι ℚ) *
            (((∏ j : Fin r, (1 - MvPolynomial.monomial (a' j) (1 : ℚ)) : MvPolynomial ι ℚ) :
                MvPowerSeries ι ℚ) *
              directSumHilbertSeries Kdeg) := by ring
    _ = ((PC - MvPolynomial.monomial a₀ (1 : ℚ) * PK : MvPolynomial ι ℚ) : MvPowerSeries ι ℚ) := by
      rw [hPK,
        ← MvPolynomial.coeToMvPowerSeries.ringHom_apply (φ := PC - MvPolynomial.monomial a₀ 1 * PK),
        map_sub, map_mul, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
        MvPolynomial.coeToMvPowerSeries.ringHom_apply,
        MvPolynomial.coeToMvPowerSeries.ringHom_apply]

end HilbertSerreStep

/-- **Multigraded Hilbert–Serre theorem**: for a finitely generated `MvPolynomial (Fin r) ℚ`-module
`W` decomposed internally as `⨁ e, Wdeg e` (`e : ι →₀ ℕ`) where each variable `X j` shifts
degrees by a nonzero multi-index `a j ≠ 0`, multiplying `directSumHilbertSeries Wdeg` by
`∏ j : Fin r, (1 - MvPolynomial.monomial (a j) 1)` yields a multivariate polynomial in
`MvPolynomial ι ℚ`. -/
theorem hilbert_serre {ι : Type*} [DecidableEq (ι →₀ ℕ)] {r : ℕ} (a : Fin r → (ι →₀ ℕ))
    (ha : ∀ j, a j ≠ 0)
    {W : Type*} [AddCommGroup W] [Module ℚ W] [Module (MvPolynomial (Fin r) ℚ) W]
    [IsScalarTower ℚ (MvPolynomial (Fin r) ℚ) W]
    [Module.Finite (MvPolynomial (Fin r) ℚ) W]
    (Wdeg : (ι →₀ ℕ) → Submodule ℚ W) (hInt : DirectSum.IsInternal Wdeg)
    (hHom : ∀ j e (w : W), w ∈ Wdeg e →
      (MvPolynomial.X j : MvPolynomial (Fin r) ℚ) • w ∈ Wdeg (e + a j)) :
    ∃ P : MvPolynomial ι ℚ,
      ((∏ j : Fin r, (1 - MvPolynomial.monomial (a j) (1 : ℚ)) :
          MvPolynomial ι ℚ) : MvPowerSeries ι ℚ) *
        directSumHilbertSeries Wdeg =
      (P : MvPowerSeries ι ℚ) := by
  induction r generalizing W with
  | zero => exact hilbert_serre_base a Wdeg hInt
  | succ r ih => exact hilbert_serre_step (fun a' ha' ↦ ih a' ha') a ha Wdeg hInt hHom

private lemma isUnit_constantCoeff_prod_one_sub {ι R : Type*} [CommRing R] {r : ℕ}
    (a : Fin r → ι →₀ ℕ) (ha : ∀ j, a j ≠ 0) :
    IsUnit (MvPolynomial.constantCoeff
      (∏ j : Fin r, (1 - MvPolynomial.monomial (a j) (1 : R)))) := by
  classical
  rw [map_prod]
  refine Finset.prod_induction _ _ (fun _ _ h₁ h₂ ↦ h₁.mul h₂) isUnit_one fun j _ ↦ ?_
  rw [map_sub, map_one, MvPolynomial.constantCoeff_monomial, ite_eq_right (ha j), sub_zero]
  exact isUnit_one

/-- Under the hypotheses of `MvPowerSeries.hilbert_serre`, the multigraded Hilbert series
`directSumHilbertSeries Wdeg` is rational in `MvPowerSeries ι ℚ`. -/
theorem isRational_hilbertSeries_of_directSum {ι : Type*} [DecidableEq (ι →₀ ℕ)]
    {r : ℕ} (a : Fin r → (ι →₀ ℕ)) (ha : ∀ j, a j ≠ 0)
    {W : Type*} [AddCommGroup W] [Module ℚ W] [Module (MvPolynomial (Fin r) ℚ) W]
    [IsScalarTower ℚ (MvPolynomial (Fin r) ℚ) W]
    [Module.Finite (MvPolynomial (Fin r) ℚ) W]
    (Wdeg : (ι →₀ ℕ) → Submodule ℚ W) (hInt : DirectSum.IsInternal Wdeg)
    (hHom : ∀ j e (w : W), w ∈ Wdeg e →
      (MvPolynomial.X j : MvPolynomial (Fin r) ℚ) • w ∈ Wdeg (e + a j)) :
    (directSumHilbertSeries Wdeg).IsRational :=
  let ⟨P, hP⟩ := hilbert_serre a ha Wdeg hInt hHom
  ⟨P, _, isUnit_constantCoeff_prod_one_sub a ha, hP⟩

end GeneralHilbertSerre

/-! ### Monoid-module multigraded Hilbert–Serre theorem -/

section MonoidModuleHilbertSerre

/-- The fiber of `Y : SubAddAction N ((ι →₀ ℕ) × X)` over a multi-degree `e : ι →₀ ℕ`. -/
def gradedFiber {ι M X : Type*} [AddCommMonoid M] [AddAction M X]
    {N : AddSubmonoid ((ι →₀ ℕ) × M)} (Y : SubAddAction N ((ι →₀ ℕ) × X))
    (e : ι →₀ ℕ) : Set X :=
  {x : X | (e, x) ∈ Y}

/-- Unfolding formula for `MvPowerSeries.gradedFiber`. -/
theorem gradedFiber_def {ι M X : Type*} [AddCommMonoid M] [AddAction M X]
    {N : AddSubmonoid ((ι →₀ ℕ) × M)} (Y : SubAddAction N ((ι →₀ ℕ) × X))
    (e : ι →₀ ℕ) :
    gradedFiber Y e = {x : X | (e, x) ∈ Y} :=
  rfl

@[simp]
theorem mem_gradedFiber_iff {ι M X : Type*} [AddCommMonoid M] [AddAction M X]
    {N : AddSubmonoid ((ι →₀ ℕ) × M)} (Y : SubAddAction N ((ι →₀ ℕ) × X))
    (e : ι →₀ ℕ) (x : X) :
    x ∈ gradedFiber Y e ↔ (e, x) ∈ Y :=
  Iff.rfl

/-- Every graded fiber `gradedFiber Y e` of a finitely generated `SubAddAction` over a submonoid
generated by a finite set `N'` with nonzero multi-degrees `p.1 ≠ 0` is finite. -/
theorem finite_gradedFiber {ι M X : Type*} [AddCommMonoid M] [AddAction M X]
    {N' : Set ((ι →₀ ℕ) × M)} (hN'_fin : N'.Finite) (hN'_nz : ∀ p ∈ N', p.1 ≠ 0)
    (Y : SubAddAction (AddSubmonoid.closure N') ((ι →₀ ℕ) × X)) (hY : Y.FG)
    (e : ι →₀ ℕ) : (gradedFiber Y e).Finite := by
  classical
  let F := hN'_fin.toFinset
  let r := F.card
  let eF := F.equivFin.symm
  let g : Fin r → (ι →₀ ℕ) × M := fun j ↦ (eF j).1
  have hrange : Set.range g = N' := by
    ext p
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ hN'_fin.mem_toFinset.mp (eF j).2,
      fun hp ↦ ⟨eF.symm ⟨p, hN'_fin.mem_toFinset.mpr hp⟩, by simp [g]⟩⟩
  obtain ⟨S, hS⟩ := SubAddAction.fg_iff.mp hY
  let Φ : (Fin r → Fin (e.degree + 1)) × ((ι →₀ ℕ) × X) → X :=
    fun q ↦ (∑ j : Fin r, (q.1 j : ℕ) • (g j).2) +ᵥ q.2.2
  refine (((Finset.univ : Finset (Fin r → Fin (e.degree + 1))) ×ˢ S).image Φ).finite_toSet.subset ?_
  intro x hx
  rw [mem_gradedFiber_iff, hS, PaperLib.SubAddAction.mem_closure_iff] at hx
  obtain ⟨n, s, hs, hns⟩ := hx
  have hn_mem : (n : (ι →₀ ℕ) × M) ∈ AddSubmonoid.closure (Set.range g) := by
    rw [hrange]; exact n.2
  obtain ⟨c, hc⟩ := (mem_addSubmonoid_closure_range_iff g).mp hn_mem
  have hsum_fst : (∑ j : Fin r, c j • (g j).1) = (n : (ι →₀ ℕ) × M).1 := by
    have h := congrArg Prod.fst hc
    rw [Finsupp.sum_fintype c (fun j k ↦ k • g j) (fun _ ↦ zero_smul ℕ _)] at h
    simpa [Prod.fst_sum, Prod.smul_fst] using h
  have hsum_snd : (∑ j : Fin r, c j • (g j).2) = (n : (ι →₀ ℕ) × M).2 := by
    have h := congrArg Prod.snd hc
    rw [Finsupp.sum_fintype c (fun j k ↦ k • g j) (fun _ ↦ zero_smul ℕ _)] at h
    simpa [Prod.snd_sum, Prod.smul_snd] using h
  have hfst : (∑ j : Fin r, c j • (g j).1) + s.1 = e := by
    have h1 : (n : (ι →₀ ℕ) × M).1 + s.1 = e := congrArg Prod.fst hns; rwa [← hsum_fst] at h1
  have hsnd : (∑ j : Fin r, c j • (g j).2) +ᵥ s.2 = x := by
    have h1 : (n : (ι →₀ ℕ) × M).2 +ᵥ s.2 = x := congrArg Prod.snd hns; rwa [← hsum_snd] at h1
  have hc_le : ∀ j : Fin r, c j ≤ e.degree := fun j ↦ by
    have hdeg := congrArg Finsupp.degree hfst
    simp only [map_add, map_sum, map_nsmul, smul_eq_mul] at hdeg
    have hgj_pos : 1 ≤ (g j).1.degree := Nat.pos_of_ne_zero
      (mt (Finsupp.degree_eq_zero_iff (g j).1).mp
        (hN'_nz (g j) (hN'_fin.mem_toFinset.mp (eF j).2)))
    have hterm := (Nat.le_mul_of_pos_right (c j) hgj_pos).trans
      (Finset.single_le_sum (f := fun i : Fin r ↦ c i * (g i).1.degree)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
    omega
  rw [Finset.mem_coe, Finset.mem_image]
  exact ⟨(fun j ↦ ⟨c j, Nat.lt_succ_of_le (hc_le j)⟩, s),
    Finset.mem_product.mpr ⟨Finset.mem_univ _, hs⟩, by simpa [Φ] using hsnd⟩

/-- The multigraded Hilbert series of `Y : SubAddAction N ((ι →₀ ℕ) × X)` in `MvPowerSeries ι ℤ`,
whose `e`-th coefficient is `(Nat.card (gradedFiber Y e) : ℤ)`. -/
def hilbertSeries {ι M X : Type*} [AddCommMonoid M] [AddAction M X]
    {N : AddSubmonoid ((ι →₀ ℕ) × M)} (Y : SubAddAction N ((ι →₀ ℕ) × X)) :
    MvPowerSeries ι ℤ :=
  fun e ↦ (Nat.card (gradedFiber Y e) : ℤ)

/-- Unfolding formula for `MvPowerSeries.hilbertSeries`. -/
theorem hilbertSeries_def {ι M X : Type*} [AddCommMonoid M] [AddAction M X]
    {N : AddSubmonoid ((ι →₀ ℕ) × M)} (Y : SubAddAction N ((ι →₀ ℕ) × X)) :
    hilbertSeries Y = fun e ↦ (Nat.card (gradedFiber Y e) : ℤ) :=
  rfl

@[simp]
theorem coeff_hilbertSeries {ι M X : Type*} [AddCommMonoid M] [AddAction M X]
    {N : AddSubmonoid ((ι →₀ ℕ) × M)} (Y : SubAddAction N ((ι →₀ ℕ) × X)) (e : ι →₀ ℕ) :
    coeff e (hilbertSeries Y) = (Nat.card (gradedFiber Y e) : ℤ) :=
  rfl

/-- Mapping `MvPowerSeries.hilbertSeries Y` to `ℚ` yields the series with `e`-th coefficient
`(Nat.card (gradedFiber Y e) : ℚ)`. -/
theorem map_intCast_hilbertSeries {ι M X : Type*} [AddCommMonoid M] [AddAction M X]
    {N : AddSubmonoid ((ι →₀ ℕ) × M)} (Y : SubAddAction N ((ι →₀ ℕ) × X)) :
    MvPowerSeries.map (Int.castRingHom ℚ) (hilbertSeries Y) =
      fun e ↦ (Nat.card (gradedFiber Y e) : ℚ) := by
  ext e; simp only [coeff_map, coeff_hilbertSeries, eq_intCast, Int.cast_natCast]; rfl

private lemma exists_rat_poly_mul_directSumHilbertSeries {ι M X : Type*}
    [AddCommMonoid M] [AddAction M X]
    {N' : Set ((ι →₀ ℕ) × M)} (hN'_fin : N'.Finite) (hN'_nz : ∀ p ∈ N', p.1 ≠ 0)
    (Y : SubAddAction (AddSubmonoid.closure N') ((ι →₀ ℕ) × X)) (hY : Y.FG) :
    ∃ (r : ℕ) (a : Fin r → ι →₀ ℕ) (P_rat : MvPolynomial ι ℚ),
      (∀ j, a j ≠ 0) ∧
      ((∏ j : Fin r, (1 - MvPolynomial.monomial (a j) (1 : ℚ)) : MvPolynomial ι ℚ) :
          MvPowerSeries ι ℚ) *
        directSumHilbertSeries (fun e ↦ Finsupp.supported ℚ ℚ {y : ↥Y | y.1.1 = e}) =
      (P_rat : MvPowerSeries ι ℚ) := by
  classical
  have hdec : DecidableEq (ι →₀ ℕ) := Classical.decEq _
  let F := hN'_fin.toFinset
  let r := F.card
  let eF := F.equivFin.symm
  let g : Fin r → AddSubmonoid.closure N' :=
    fun j ↦ ⟨(eF j).1, AddSubmonoid.subset_closure (hN'_fin.mem_toFinset.mp (eF j).2)⟩
  let a : Fin r → ι →₀ ℕ := fun j ↦ (g j : (ι →₀ ℕ) × M).1
  have ha : ∀ j, a j ≠ 0 :=
    fun j ↦ hN'_nz (g j : (ι →₀ ℕ) × M) (hN'_fin.mem_toFinset.mp (eF j).2)
  have hrange : Set.range (fun j ↦ (g j : (ι →₀ ℕ) × M)) = N' := by
    ext p
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ hN'_fin.mem_toFinset.mp (eF j).2,
      fun hp ↦ ⟨eF.symm ⟨p, hN'_fin.mem_toFinset.mpr hp⟩, by simp [g]⟩⟩
  let W := ↥Y →₀ ℚ
  let μ : (Fin r →₀ ℕ) →+ AddSubmonoid.closure N' :=
    { toFun := fun c ↦ c.sum fun j k ↦ k • g j
      map_zero' := by simp
      map_add' := fun c₁ c₂ ↦
        Finsupp.sum_add_index' (fun j ↦ zero_smul ℕ (g j)) (fun j b₁ b₂ ↦ add_smul b₁ b₂ (g j)) }
  let L : Multiplicative (Fin r →₀ ℕ) →* Module.End ℚ W :=
    { toFun := fun c ↦ Finsupp.lmapDomain ℚ ℚ (fun y : ↥Y ↦ μ c.toAdd +ᵥ y)
      map_one' := by ext y; simp [μ, zero_vadd]
      map_mul' := fun c₁ c₂ ↦ by ext y; simp [toAdd_mul, map_add, add_vadd] }
  let algEnd : MvPolynomial (Fin r) ℚ →ₐ[ℚ] Module.End ℚ W :=
    AddMonoidAlgebra.lift (R := ℚ) (M := Fin r →₀ ℕ) (A := Module.End ℚ W) L
  let instModW : Module (MvPolynomial (Fin r) ℚ) W := Module.compHom W algEnd.toRingHom
  have instTowerW : @IsScalarTower ℚ (MvPolynomial (Fin r) ℚ) W _ instModW.toSMul _ :=
    ⟨fun q p w ↦ by change algEnd (q • p) w = q • (algEnd p w); rw [map_smul]; rfl⟩
  let Wdeg : (ι →₀ ℕ) → Submodule ℚ W := fun e ↦ Finsupp.supported ℚ ℚ {y : ↥Y | y.1.1 = e}
  have hInt : DirectSum.IsInternal Wdeg := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    exact ⟨by
        rw [iSupIndep_def]; intro e
        refine Disjoint.mono_right
          (iSup₂_le fun e' he' ↦ Finsupp.supported_mono (s := {y : ↥Y | y.1.1 = e'})
            (t := {y : ↥Y | y.1.1 ≠ e}) fun y hy heq ↦ he' (hy.symm.trans heq))
          (Finsupp.disjoint_supported_supported (Set.disjoint_left.mpr fun y h1 h2 ↦ h2 h1)),
      by
        rw [eq_top_iff, ← Finsupp.supported_univ (M := ℚ) (R := ℚ) (α := ↥Y),
          ← Finsupp.supported_iUnion]
        exact Finsupp.supported_mono fun y _ ↦ Set.mem_iUnion.mpr ⟨y.1.1, rfl⟩⟩
  have hHom : ∀ j e (w : W), w ∈ Wdeg e →
      @HSMul.hSMul (MvPolynomial (Fin r) ℚ) W W (@instHSMul _ _ instModW.toSMul)
        (MvPolynomial.X j) w ∈ Wdeg (e + a j) := fun j e w hw ↦ by
    have hμj : μ (Finsupp.single j 1) = g j := by
      change (Finsupp.single j 1).sum (fun i k ↦ k • g i) = g j
      rw [Finsupp.sum_single_index (zero_smul ℕ (g j)), one_smul]
    have hX : algEnd (MvPolynomial.X j) =
        Finsupp.lmapDomain ℚ ℚ (fun y : ↥Y ↦ g j +ᵥ y) := by
      change algEnd (AddMonoidAlgebra.single (Finsupp.single j 1) (1 : ℚ)) = _
      rw [AddMonoidAlgebra.lift_single, one_smul]; simp [L, hμj]
    change algEnd (MvPolynomial.X j) w ∈ Wdeg (e + a j)
    rw [hX]
    have him : (Finsupp.supported ℚ ℚ {y : ↥Y | y.1.1 = e}).map
        (Finsupp.lmapDomain ℚ ℚ (fun y : ↥Y ↦ g j +ᵥ y)) ≤ Wdeg (e + a j) := by
      rw [Finsupp.lmapDomain_supported]
      refine Finsupp.supported_mono ?_
      rintro _ ⟨y, hy, rfl⟩
      change (g j : (ι →₀ ℕ) × M).1 + y.1.1 = e + a j
      change y.1.1 = e at hy
      rw [hy, add_comm]
    exact him (Submodule.mem_map_of_mem hw)
  have hfinW : @Module.Finite (MvPolynomial (Fin r) ℚ) W _ _ instModW := by
    obtain ⟨S, hS⟩ := SubAddAction.fg_iff.mp hY
    let gens : Finset W := S.attach.image fun s ↦
      Finsupp.single ⟨s.1, by rw [hS]; exact SubAddAction.subset_closure s.2⟩ (1 : ℚ)
    refine @Module.Finite.of_fg_top _ _ _ _ instModW ⟨gens, eq_top_iff.mpr fun w _ ↦ ?_⟩
    rw [← Finsupp.sum_single w, Finsupp.sum]
    refine sum_mem fun y _ ↦ ?_
    have hsingle_mem : Finsupp.single y (1 : ℚ) ∈
        @Submodule.span (MvPolynomial (Fin r) ℚ) W _ _ instModW (gens : Set W) := by
      have hy_mem : y.1 ∈ SubAddAction.closure (AddSubmonoid.closure N')
          (S : Set ((ι →₀ ℕ) × X)) := by rw [← hS]; exact y.2
      obtain ⟨n, s, hs, hns⟩ := PaperLib.SubAddAction.mem_closure_iff.mp hy_mem
      have hn_mem : (n : (ι →₀ ℕ) × M) ∈
          AddSubmonoid.closure (Set.range (fun j ↦ (g j : (ι →₀ ℕ) × M))) := by
        rw [hrange]; exact n.2
      obtain ⟨c, hc⟩ := (mem_addSubmonoid_closure_range_iff _).mp hn_mem
      have hμc : μ c = n := Subtype.ext (by simpa [μ] using hc)
      have hy_eq : y = μ c +ᵥ ⟨s, by rw [hS]; exact SubAddAction.subset_closure hs⟩ :=
        Subtype.ext (by rw [hμc]; exact hns.symm)
      have hact : @HSMul.hSMul (MvPolynomial (Fin r) ℚ) W W (@instHSMul _ _ instModW.toSMul)
          (MvPolynomial.monomial c (1 : ℚ))
          (Finsupp.single ⟨s, by rw [hS]; exact SubAddAction.subset_closure hs⟩ (1 : ℚ)) =
          Finsupp.single y (1 : ℚ) := by
        change algEnd (AddMonoidAlgebra.single c (1 : ℚ)) _ = _
        rw [AddMonoidAlgebra.lift_single, one_smul]
        change Finsupp.lmapDomain ℚ ℚ (fun z : ↥Y ↦ μ c +ᵥ z) _ = _
        rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, ← hy_eq]
      rw [← hact]
      exact @Submodule.smul_mem _ _ _ _ instModW _ _ _
        (Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨⟨s, hs⟩, Finset.mem_attach _ _, rfl⟩)))
    have hw_eq : Finsupp.single y (w y) =
        @HSMul.hSMul (MvPolynomial (Fin r) ℚ) W W (@instHSMul _ _ instModW.toSMul)
          (MvPolynomial.C (w y)) (Finsupp.single y (1 : ℚ)) := by
      change _ = algEnd (algebraMap ℚ (MvPolynomial (Fin r) ℚ) (w y)) _
      rw [AlgHom.commutes]
      change Finsupp.single y (w y) = (w y) • Finsupp.single y (1 : ℚ)
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hw_eq]
    exact @Submodule.smul_mem _ _ _ _ instModW _ _ _ hsingle_mem
  obtain ⟨P_rat, hP_rat⟩ :=
    @hilbert_serre ι hdec r a ha W _ _ instModW instTowerW hfinW Wdeg hInt hHom
  exact ⟨r, a, P_rat, ha, hP_rat⟩

/-- **Monoid-module multigraded Hilbert–Serre theorem** (polynomial-denominator form over `ℤ`):
if `N' ⊆ (ι →₀ ℕ) × M` is finite with `∀ p ∈ N', p.1 ≠ 0` and
`Y : SubAddAction (AddSubmonoid.closure N') ((ι →₀ ℕ) × X)` is finitely generated, then there exist
`r : ℕ`, nonzero multi-indices `a : Fin r → ι →₀ ℕ`, and `P : MvPolynomial ι ℤ` such that
`(∏ j, (1 - MvPolynomial.monomial (a j) 1)) * hilbertSeries Y = P`. -/
theorem exists_mul_prod_one_sub_monomial_eq_hilbertSeries {ι M X : Type*}
    [AddCommMonoid M] [AddAction M X]
    {N' : Set ((ι →₀ ℕ) × M)} (hN'_fin : N'.Finite) (hN'_nz : ∀ p ∈ N', p.1 ≠ 0)
    (Y : SubAddAction (AddSubmonoid.closure N') ((ι →₀ ℕ) × X)) (hY : Y.FG) :
    ∃ (r : ℕ) (a : Fin r → ι →₀ ℕ) (P : MvPolynomial ι ℤ),
      (∀ j, a j ≠ 0) ∧
      ((∏ j : Fin r, (1 - MvPolynomial.monomial (a j) (1 : ℤ)) : MvPolynomial ι ℤ) :
          MvPowerSeries ι ℤ) * hilbertSeries Y =
        (P : MvPowerSeries ι ℤ) := by
  classical
  obtain ⟨r, a, P_rat, ha, hP_rat⟩ :=
    exists_rat_poly_mul_directSumHilbertSeries hN'_fin hN'_nz Y hY
  let Wdeg : (ι →₀ ℕ) → Submodule ℚ (↥Y →₀ ℚ) := fun e ↦ Finsupp.supported ℚ ℚ {y : ↥Y | y.1.1 = e}
  have hfinrank_eq : ∀ e, Module.finrank ℚ (Wdeg e) = Nat.card (gradedFiber Y e) := fun e ↦ by
    have hfib : (gradedFiber Y e).Finite := finite_gradedFiber hN'_fin hN'_nz Y hY e
    have hfin_sub : Finite (gradedFiber Y e) := hfib.to_subtype
    have hft := Fintype.ofFinite (gradedFiber Y e)
    let fibEquiv : {y : ↥Y | y.1.1 = e} ≃ gradedFiber Y e :=
      { toFun := fun y ↦ ⟨y.1.1.2, by
          have hy : (y.1.1.1, y.1.1.2) ∈ Y := y.1.2
          have hye : y.1.1.1 = e := y.2
          rwa [hye] at hy⟩
        invFun := fun x ↦ ⟨⟨(e, x.1), x.2⟩, rfl⟩
        left_inv := fun y ↦ Subtype.ext (Subtype.ext (Prod.ext y.2.symm rfl))
        right_inv := fun _ ↦ rfl }
    let eLin : Wdeg e ≃ₗ[ℚ] (gradedFiber Y e → ℚ) :=
      (Finsupp.supportedEquivFinsupp {y : ↥Y | y.1.1 = e}).trans
        ((Finsupp.domLCongr fibEquiv).trans (Finsupp.linearEquivFunOnFinite ℚ ℚ (gradedFiber Y e)))
    rw [eLin.finrank_eq, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
  have hH_map : MvPowerSeries.map (Int.castRingHom ℚ) (hilbertSeries Y) =
      directSumHilbertSeries Wdeg := by
    ext e
    rw [map_intCast_hilbertSeries, coeff_directSumHilbertSeries, hfinrank_eq e]
    rfl
  let D_int : MvPolynomial ι ℤ := ∏ j : Fin r, (1 - MvPolynomial.monomial (a j) (1 : ℤ))
  let F_int : MvPowerSeries ι ℤ := (D_int : MvPowerSeries ι ℤ) * hilbertSeries Y
  have hF_map : MvPowerSeries.map (Int.castRingHom ℚ) F_int = (P_rat : MvPowerSeries ι ℚ) := by
    have hD_coe : MvPowerSeries.map (Int.castRingHom ℚ) (D_int : MvPowerSeries ι ℤ) =
        ((MvPolynomial.map (Int.castRingHom ℚ) D_int : MvPolynomial ι ℚ) : MvPowerSeries ι ℚ) := by
      ext e; simp [MvPolynomial.coeff_map]
    have hD_map : MvPolynomial.map (Int.castRingHom ℚ) D_int =
        ∏ j : Fin r, (1 - MvPolynomial.monomial (a j) (1 : ℚ)) := by
      simp [D_int, MvPolynomial.map_monomial]
    rw [← hP_rat, ← hD_map, ← hD_coe, ← hH_map, ← map_mul]
  let P_int : MvPolynomial ι ℤ := ∑ e ∈ P_rat.support, MvPolynomial.monomial e (F_int.coeff e)
  refine ⟨r, a, P_int, ha, ?_⟩
  change F_int = (P_int : MvPowerSeries ι ℤ)
  ext e
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
  by_cases he : e ∈ P_rat.support
  · rw [Finset.sum_eq_single e (fun b _ hbe ↦ by simp [MvPolynomial.coeff_monomial, hbe])
      (fun hne ↦ (hne he).elim)]; simp
  · have hP0 : P_rat.coeff e = 0 := MvPolynomial.notMem_support_iff.mp he
    have hFe0 : F_int.coeff e = 0 := by
      simpa [hP0] using congrArg (MvPowerSeries.coeff e) hF_map
    rw [hFe0]
    exact (Finset.sum_eq_zero fun b hb ↦ by
      simp [MvPolynomial.coeff_monomial, show b ≠ e from fun h ↦ he (h ▸ hb)]).symm

/-- **Monoid-module multigraded Hilbert–Serre theorem** (rationality in `MvPowerSeries ι ℤ`). -/
theorem isRational_hilbertSeries {ι M X : Type*} [AddCommMonoid M] [AddAction M X]
    {N' : Set ((ι →₀ ℕ) × M)} (hN'_fin : N'.Finite) (hN'_nz : ∀ p ∈ N', p.1 ≠ 0)
    (Y : SubAddAction (AddSubmonoid.closure N') ((ι →₀ ℕ) × X)) (hY : Y.FG) :
    (hilbertSeries Y).IsRational :=
  let ⟨_, a, P, ha, hP⟩ := exists_mul_prod_one_sub_monomial_eq_hilbertSeries hN'_fin hN'_nz Y hY
  ⟨P, _, isUnit_constantCoeff_prod_one_sub a ha, hP⟩

/-- Rationality of the monoid-module multigraded Hilbert series over `ℚ`. -/
theorem isRational_hilbertSeries_rat {ι M X : Type*} [AddCommMonoid M] [AddAction M X]
    {N' : Set ((ι →₀ ℕ) × M)} (hN'_fin : N'.Finite) (hN'_nz : ∀ p ∈ N', p.1 ≠ 0)
    (Y : SubAddAction (AddSubmonoid.closure N') ((ι →₀ ℕ) × X)) (hY : Y.FG) :
    (MvPowerSeries.map (Int.castRingHom ℚ) (hilbertSeries Y)).IsRational :=
  (isRational_hilbertSeries hN'_fin hN'_nz Y hY).map (Int.castRingHom ℚ)

end MonoidModuleHilbertSerre

/-! ### Finite-coordinate `(Fin d → ℕ) × M` specialization -/

section FinWrapper

/-- The fiber of `Y : SubAddAction N ((Fin d → ℕ) × X)` over a tuple `a : Fin d → ℕ`. -/
def gradedFiberFin {d : ℕ} {M X : Type*} [AddCommMonoid M] [AddAction M X]
    {N : AddSubmonoid ((Fin d → ℕ) × M)} (Y : SubAddAction N ((Fin d → ℕ) × X))
    (a : Fin d → ℕ) : Set X :=
  {x : X | (a, x) ∈ Y}

/-- Unfolding formula for `MvPowerSeries.gradedFiberFin`. -/
theorem gradedFiberFin_def {d : ℕ} {M X : Type*} [AddCommMonoid M] [AddAction M X]
    {N : AddSubmonoid ((Fin d → ℕ) × M)} (Y : SubAddAction N ((Fin d → ℕ) × X))
    (a : Fin d → ℕ) :
    gradedFiberFin Y a = {x : X | (a, x) ∈ Y} :=
  rfl

@[simp]
theorem mem_gradedFiberFin_iff {d : ℕ} {M X : Type*} [AddCommMonoid M] [AddAction M X]
    {N : AddSubmonoid ((Fin d → ℕ) × M)} (Y : SubAddAction N ((Fin d → ℕ) × X))
    (a : Fin d → ℕ) (x : X) :
    x ∈ gradedFiberFin Y a ↔ (a, x) ∈ Y :=
  Iff.rfl

/-- The multigraded Hilbert series of `Y : SubAddAction N ((Fin d → ℕ) × X)` in
`MvPowerSeries (Fin d) ℤ`. -/
def hilbertSeriesFin {d : ℕ} {M X : Type*} [AddCommMonoid M] [AddAction M X]
    {N : AddSubmonoid ((Fin d → ℕ) × M)} (Y : SubAddAction N ((Fin d → ℕ) × X)) :
    MvPowerSeries (Fin d) ℤ :=
  fun e : Fin d →₀ ℕ ↦ (Nat.card (gradedFiberFin Y e) : ℤ)

/-- Unfolding formula for `MvPowerSeries.hilbertSeriesFin`. -/
theorem hilbertSeriesFin_def {d : ℕ} {M X : Type*} [AddCommMonoid M] [AddAction M X]
    {N : AddSubmonoid ((Fin d → ℕ) × M)} (Y : SubAddAction N ((Fin d → ℕ) × X)) :
    hilbertSeriesFin Y = fun e : Fin d →₀ ℕ ↦ (Nat.card (gradedFiberFin Y e) : ℤ) :=
  rfl

@[simp]
theorem coeff_hilbertSeriesFin {d : ℕ} {M X : Type*} [AddCommMonoid M] [AddAction M X]
    {N : AddSubmonoid ((Fin d → ℕ) × M)} (Y : SubAddAction N ((Fin d → ℕ) × X))
    (e : Fin d →₀ ℕ) :
    coeff e (hilbertSeriesFin Y) = (Nat.card (gradedFiberFin Y e) : ℤ) :=
  rfl

private def finAddEquiv (d : ℕ) : (Fin d →₀ ℕ) ≃+ (Fin d → ℕ) where
  toEquiv := Finsupp.equivFunOnFinite
  map_add' _ _ := rfl

private theorem fin_transport_exists {d : ℕ} {M X : Type*} [AddCommMonoid M] [AddAction M X]
    {N' : Set ((Fin d → ℕ) × M)} (hN'_fin : N'.Finite) (hN'_nz : ∀ p ∈ N', p.1 ≠ 0)
    (Y : SubAddAction (AddSubmonoid.closure N') ((Fin d → ℕ) × X)) (hY : Y.FG) :
    ∃ (N₀' : Set ((Fin d →₀ ℕ) × M))
      (Y₀ : SubAddAction (AddSubmonoid.closure N₀') ((Fin d →₀ ℕ) × X)),
      N₀'.Finite ∧ (∀ p ∈ N₀', p.1 ≠ 0) ∧ Y₀.FG ∧
      (∀ e : Fin d →₀ ℕ, gradedFiber Y₀ e = gradedFiberFin Y (⇑e)) ∧
      hilbertSeries Y₀ = hilbertSeriesFin Y := by
  let φM : ((Fin d →₀ ℕ) × M) ≃+ ((Fin d → ℕ) × M) :=
    AddEquiv.prodCongr (finAddEquiv d) (AddEquiv.refl M)
  let φX : ((Fin d →₀ ℕ) × X) ≃ ((Fin d → ℕ) × X) :=
    Equiv.prodCongr (finAddEquiv d).toEquiv (Equiv.refl X)
  let N₀' : Set ((Fin d →₀ ℕ) × M) := φM ⁻¹' N'
  have hcl : AddSubmonoid.closure N₀' = (AddSubmonoid.closure N').comap φM.toAddMonoidHom := by
    have him : (AddSubmonoid.closure N₀').map φM.toAddMonoidHom = AddSubmonoid.closure N' := by
      rw [AddMonoidHom.map_mclosure, AddEquiv.coe_toAddMonoidHom,
        Set.image_preimage_eq _ φM.surjective]
    exact (AddSubmonoid.comap_map_eq_of_injective (f := φM.toAddMonoidHom)
      φM.injective (AddSubmonoid.closure N₀')).symm.trans (congrArg _ him)
  have hcl_mem : ∀ x ∈ AddSubmonoid.closure N₀', φM x ∈ AddSubmonoid.closure N' := fun x hx ↦
    AddSubmonoid.mem_comap.mp
      (show x ∈ (AddSubmonoid.closure N').comap φM.toAddMonoidHom by rw [← hcl]; exact hx)
  let Y₀ : SubAddAction (AddSubmonoid.closure N₀') ((Fin d →₀ ℕ) × X) :=
    { carrier := φX ⁻¹' (Y : Set ((Fin d → ℕ) × X))
      vadd_mem' := fun n _ hz ↦ Y.vadd_mem ⟨φM n, hcl_mem n.1 n.2⟩ hz }
  obtain ⟨S, hS⟩ := SubAddAction.fg_iff.mp hY
  let S₀ : Finset ((Fin d →₀ ℕ) × X) := S.preimage φX φX.injective.injOn
  refine ⟨N₀', Y₀, hN'_fin.preimage φM.injective.injOn,
    fun p hp h0 ↦ hN'_nz (φM p) hp (by change finAddEquiv d p.1 = 0; rw [h0, map_zero]),
    SubAddAction.fg_iff.mpr ⟨S₀, by
      ext z; rw [PaperLib.SubAddAction.mem_closure_iff]
      constructor
      · intro hz
        have hzY : φX z ∈ Y := hz
        rw [hS, PaperLib.SubAddAction.mem_closure_iff] at hzY
        obtain ⟨m, s, hs, hms⟩ := hzY
        have hm₀ : φM.symm m.1 ∈ AddSubmonoid.closure N₀' := by rw [hcl]; exact m.2
        refine ⟨⟨φM.symm m.1, hm₀⟩, φX.symm s, by simp [S₀, hs], φX.injective ?_⟩
        have hm1 : finAddEquiv d (φM.symm m.1).1 = (m : (Fin d → ℕ) × M).1 :=
          congrArg Prod.fst (φM.apply_symm_apply m.1)
        have hm2 : (φM.symm m.1).2 = (m : (Fin d → ℕ) × M).2 :=
          congrArg Prod.snd (φM.apply_symm_apply m.1)
        change (finAddEquiv d ((φM.symm m.1).1 + (finAddEquiv d).symm s.1),
          (φM.symm m.1).2 +ᵥ s.2) = (finAddEquiv d z.1, z.2)
        rw [map_add, hm1, hm2, (finAddEquiv d).apply_symm_apply]
        exact hms
      · rintro ⟨n, s, hs, rfl⟩
        exact Y₀.vadd_mem n (by
          change φX s ∈ Y; rw [hS]; exact SubAddAction.subset_closure (by simpa [S₀] using hs))⟩,
    fun _ ↦ rfl, rfl⟩

/-- Every graded fiber `gradedFiberFin Y a` of a finitely generated `SubAddAction` over
`AddSubmonoid.closure N'` (`N' ⊆ (Fin d → ℕ) × M` finite with `p.1 ≠ 0`) is finite. -/
theorem finite_gradedFiberFin {d : ℕ} {M X : Type*} [AddCommMonoid M] [AddAction M X]
    {N' : Set ((Fin d → ℕ) × M)} (hN'_fin : N'.Finite) (hN'_nz : ∀ p ∈ N', p.1 ≠ 0)
    (Y : SubAddAction (AddSubmonoid.closure N') ((Fin d → ℕ) × X)) (hY : Y.FG)
    (a : Fin d → ℕ) : (gradedFiberFin Y a).Finite := by
  obtain ⟨N₀', Y₀, hN₀'_fin, hN₀'_nz, hY₀_fg, hfib, _⟩ :=
    fin_transport_exists hN'_fin hN'_nz Y hY
  let e : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm a
  have ha : (⇑e : Fin d → ℕ) = a := Finsupp.equivFunOnFinite.apply_symm_apply a
  rw [← ha, ← hfib e]
  exact finite_gradedFiber hN₀'_fin hN₀'_nz Y₀ hY₀_fg e

/-- Polynomial-denominator form of `MvPowerSeries.hilbertSeriesFin`. -/
theorem exists_mul_prod_one_sub_monomial_eq_hilbertSeriesFin {d : ℕ} {M X : Type*}
    [AddCommMonoid M] [AddAction M X]
    {N' : Set ((Fin d → ℕ) × M)} (hN'_fin : N'.Finite) (hN'_nz : ∀ p ∈ N', p.1 ≠ 0)
    (Y : SubAddAction (AddSubmonoid.closure N') ((Fin d → ℕ) × X)) (hY : Y.FG) :
    ∃ (r : ℕ) (a : Fin r → Fin d →₀ ℕ) (P : MvPolynomial (Fin d) ℤ),
      (∀ j, a j ≠ 0) ∧
      ((∏ j : Fin r, (1 - MvPolynomial.monomial (a j) (1 : ℤ)) : MvPolynomial (Fin d) ℤ) :
          MvPowerSeries (Fin d) ℤ) * hilbertSeriesFin Y =
        (P : MvPowerSeries (Fin d) ℤ) := by
  obtain ⟨N₀', Y₀, hN₀'_fin, hN₀'_nz, hY₀_fg, _, hH⟩ :=
    fin_transport_exists hN'_fin hN'_nz Y hY
  rw [← hH]
  exact exists_mul_prod_one_sub_monomial_eq_hilbertSeries hN₀'_fin hN₀'_nz Y₀ hY₀_fg

/-- Rationality of `MvPowerSeries.hilbertSeriesFin Y` in `MvPowerSeries (Fin d) ℤ` when every
generator `p ∈ N'` has nonzero degree `p.1 ≠ 0`. -/
theorem isRational_hilbertSeriesFin {d : ℕ} {M X : Type*} [AddCommMonoid M] [AddAction M X]
    {N' : Set ((Fin d → ℕ) × M)} (hN'_fin : N'.Finite) (hN'_nz : ∀ p ∈ N', p.1 ≠ 0)
    (Y : SubAddAction (AddSubmonoid.closure N') ((Fin d → ℕ) × X)) (hY : Y.FG) :
    (hilbertSeriesFin Y).IsRational := by
  obtain ⟨N₀', Y₀, hN₀'_fin, hN₀'_nz, hY₀_fg, _, hH⟩ :=
    fin_transport_exists hN'_fin hN'_nz Y hY
  rw [← hH]
  exact isRational_hilbertSeries hN₀'_fin hN₀'_nz Y₀ hY₀_fg

/-- Rationality of `MvPowerSeries.hilbertSeriesFin Y` in `MvPowerSeries (Fin d) ℤ` when `0 < d`
and every generator `p ∈ N'` has strictly positive coordinates `∀ i, 0 < p.1 i`. -/
theorem isRational_hilbertSeriesFin_of_pos {d : ℕ} (hd : 0 < d) {M X : Type*}
    [AddCommMonoid M] [AddAction M X]
    {N' : Set ((Fin d → ℕ) × M)} (hN'_fin : N'.Finite)
    (hN'_pos : ∀ p ∈ N', ∀ i : Fin d, 0 < p.1 i)
    (Y : SubAddAction (AddSubmonoid.closure N') ((Fin d → ℕ) × X)) (hY : Y.FG) :
    (hilbertSeriesFin Y).IsRational := by
  refine isRational_hilbertSeriesFin hN'_fin (fun p hp h0 ↦ ?_) Y hY
  have hpos := hN'_pos p hp ⟨0, hd⟩
  rw [h0] at hpos
  exact Nat.lt_irrefl 0 hpos

end FinWrapper

/-! ### Concrete positive and sharpness witnesses -/

section Witnesses

/-- Generator set `{((1), 0), ((1), 1)}` in `(Fin 1 →₀ ℕ) × ℕ` for the `(n + 1)`-coefficient
witness series `(1 - X 0)⁻¹ ^ 2`. -/
def witnessGenSet : Set ((Fin 1 →₀ ℕ) × ℕ) :=
  {(Finsupp.single 0 1, 0), (Finsupp.single 0 1, 1)}

/-- Finitely generated `SubAddAction` generated by `{(0, 0)}` over `AddSubmonoid.closure
witnessGenSet`, whose degree-`n` fiber is `{0, 1, ..., n}`. -/
def witnessSubAddAction :
    SubAddAction (AddSubmonoid.closure witnessGenSet) ((Fin 1 →₀ ℕ) × ℕ) :=
  SubAddAction.closure (AddSubmonoid.closure witnessGenSet) {(0, 0)}

/-- The `e`-th graded fiber of `witnessSubAddAction` is the closed interval `Set.Iic (e 0)`. -/
theorem gradedFiber_witnessSubAddAction (e : Fin 1 →₀ ℕ) :
    gradedFiber witnessSubAddAction e = Set.Iic (e 0) := by
  ext x
  rw [mem_gradedFiber_iff, witnessSubAddAction, PaperLib.SubAddAction.mem_closure_iff]
  let g : Fin 2 → (Fin 1 →₀ ℕ) × ℕ := ![(Finsupp.single 0 1, 0), (Finsupp.single 0 1, 1)]
  have hrange : Set.range g = witnessGenSet := by
    ext p
    simp only [Set.mem_range, Fin.exists_fin_two, g, witnessGenSet, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    tauto
  constructor
  · rintro ⟨n, s, hs, hns⟩
    rw [Set.mem_singleton_iff] at hs; subst hs
    have hn_mem : (n : (Fin 1 →₀ ℕ) × ℕ) ∈ AddSubmonoid.closure (Set.range g) := by
      rw [hrange]; exact n.2
    obtain ⟨c, hc⟩ := (mem_addSubmonoid_closure_range_iff g).mp hn_mem
    have hns_eq : (n : (Fin 1 →₀ ℕ) × ℕ) = (e, x) := Prod.ext
      (by have hf := congrArg Prod.fst hns; change (n : (Fin 1 →₀ ℕ) × ℕ).1 + 0 = e at hf
          simpa using hf)
      (by have hs' := congrArg Prod.snd hns; change (n : (Fin 1 →₀ ℕ) × ℕ).2 + 0 = x at hs'
          simpa using hs')
    rw [hns_eq, Finsupp.sum_fintype c (fun j k ↦ k • g j) (fun _ ↦ zero_smul ℕ _),
      Fin.sum_univ_two] at hc
    have hfst := congrArg (fun p : (Fin 1 →₀ ℕ) × ℕ ↦ p.1 0) hc
    have hsnd := congrArg Prod.snd hc
    simp only [g, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Finsupp.coe_add,
      Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Finsupp.single_eq_same, mul_one, mul_zero] at hfst hsnd
    change x ≤ e 0; omega
  · intro hx; change x ≤ e 0 at hx
    have hmem_n : (e, x) ∈ AddSubmonoid.closure witnessGenSet := by
      rw [← hrange, mem_addSubmonoid_closure_range_iff]
      refine ⟨Finsupp.equivFunOnFinite.symm ![e 0 - x, x], ?_⟩
      rw [Finsupp.sum_fintype _ (fun j k ↦ k • g j) (fun _ ↦ zero_smul ℕ _), Fin.sum_univ_two]
      exact Prod.ext (Finsupp.ext fun i ↦ by
        rw [Subsingleton.elim i 0]; simp [g, Nat.sub_add_cancel hx]) (by simp [g])
    exact ⟨⟨(e, x), hmem_n⟩, (0, 0), Set.mem_singleton _, by simp⟩

/-- The `e`-th graded fiber of `witnessSubAddAction` has cardinality `e 0 + 1`. -/
theorem natCard_gradedFiber_witnessSubAddAction (e : Fin 1 →₀ ℕ) :
    Nat.card (gradedFiber witnessSubAddAction e) = e 0 + 1 := by
  rw [gradedFiber_witnessSubAddAction, Nat.card_eq_fintype_card]
  have hcard : Fintype.card (Set.Iic (e 0)) = (Finset.Iic (e 0)).card := by simp
  rw [hcard, Nat.card_Iic]

/-- Rationality witness in `MvPowerSeries (Fin 1) ℤ` for `witnessSubAddAction`:
`((1 - MvPolynomial.X 0) ^ 2) * hilbertSeries witnessSubAddAction = 1` and
`(hilbertSeries witnessSubAddAction).IsRational`. -/
theorem isRational_hilbertSeries_witnessSubAddAction :
    ((1 - MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) ^ 2 :
        MvPowerSeries (Fin 1) ℤ) * hilbertSeries witnessSubAddAction = 1 ∧
      (hilbertSeries witnessSubAddAction).IsRational := by
  have hH_eq :
      ((1 - MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) : MvPowerSeries (Fin 1) ℤ) *
          hilbertSeries witnessSubAddAction =
        geomMonomial (R := ℤ) (Finsupp.single (0 : Fin 1) 1) := by
    ext e
    have hcoe :
        ((1 - MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) :
            MvPowerSeries (Fin 1) ℤ) =
          1 - MvPowerSeries.monomial (Finsupp.single 0 1) (1 : ℤ) := by
      rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_one,
        MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X, X_def]
    rw [hcoe, sub_mul, one_mul, map_sub, coeff_monomial_mul, one_mul, coeff_hilbertSeries,
      coeff_hilbertSeries, natCard_gradedFiber_witnessSubAddAction, coeff_geomMonomial]
    have hex : ∃ k : ℕ, e = k • Finsupp.single (0 : Fin 1) 1 :=
      ⟨e 0, Finsupp.ext fun i ↦ by rw [Subsingleton.elim i 0]; simp⟩
    simp only [hex, ↓reduceIte]
    by_cases hle : Finsupp.single (0 : Fin 1) 1 ≤ e
    · have he_pos : 1 ≤ e 0 := by simpa using hle 0
      have hsub : ((e - Finsupp.single (0 : Fin 1) 1 : Fin 1 →₀ ℕ) 0) = e 0 - 1 := by simp
      simp only [hle, ↓reduceIte, natCard_gradedFiber_witnessSubAddAction]; rw [hsub]; omega
    · have he0 : e 0 = 0 := by
        by_contra hne
        exact hle fun i ↦ by
          rw [Subsingleton.elim i 0]
          simpa using Nat.succ_le_of_lt (Nat.pos_iff_ne_zero.mpr hne)
      simp [hle, he0]
  have hmul :
      ((1 - MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) ^ 2 :
          MvPowerSeries (Fin 1) ℤ) * hilbertSeries witnessSubAddAction = 1 := by
    have hcoe2 :
        (((1 - MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) ^ 2 :
            MvPolynomial (Fin 1) ℤ) : MvPowerSeries (Fin 1) ℤ) =
          ((1 - MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) :
              MvPowerSeries (Fin 1) ℤ) *
            ((1 - MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℤ) :
              MvPowerSeries (Fin 1) ℤ) := by rw [sq, MvPolynomial.coe_mul]
    rw [← MvPolynomial.coe_pow, hcoe2, mul_assoc, hH_eq]
    change ((1 - MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 1) (1 : ℤ) :
        MvPolynomial (Fin 1) ℤ) : MvPowerSeries (Fin 1) ℤ) *
      geomMonomial (R := ℤ) (Finsupp.single (0 : Fin 1) 1) = 1
    exact one_sub_monomial_mul_geomMonomial (σ := Fin 1) (R := ℤ)
      (a := Finsupp.single 0 1) (by simp)
  exact ⟨hmul, ⟨1, (1 - MvPolynomial.X 0) ^ 2,
    by simp [MvPolynomial.constantCoeff_X], by simpa using hmul⟩⟩

/-- Negative sharpness witness when `(0, 1) ∈ N'`: dropping the `p.1 ≠ 0` hypothesis makes the
degree-`0` fiber infinite, and totalized `Nat.card` collapses `hilbertSeries` at `0` to `0`. -/
def sharpnessZeroDegSubAddAction :
    SubAddAction (AddSubmonoid.closure ({((0 : Fin 1 →₀ ℕ), (1 : ℕ))} :
        Set ((Fin 1 →₀ ℕ) × ℕ))) ((Fin 1 →₀ ℕ) × ℕ) :=
  SubAddAction.closure _ {(0, 0)}

/-- Dropping `p.1 ≠ 0` (`sharpnessZeroDegSubAddAction`) produces an infinite degree-`0` fiber and
causes `Nat.card` to evaluate `hilbertSeries` at `0` to `0`. -/
theorem infinite_gradedFiber_sharpnessZeroDeg :
    (gradedFiber sharpnessZeroDegSubAddAction 0).Infinite ∧
      hilbertSeries sharpnessZeroDegSubAddAction 0 = 0 := by
  have huniv : gradedFiber sharpnessZeroDegSubAddAction 0 = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun n ↦ by
      rw [mem_gradedFiber_iff, sharpnessZeroDegSubAddAction, PaperLib.SubAddAction.mem_closure_iff]
      have hn : ((0 : Fin 1 →₀ ℕ), n) ∈
          AddSubmonoid.closure ({((0 : Fin 1 →₀ ℕ), (1 : ℕ))} : Set ((Fin 1 →₀ ℕ) × ℕ)) := by
        rw [show ((0 : Fin 1 →₀ ℕ), n) = n • ((0 : Fin 1 →₀ ℕ), (1 : ℕ)) by ext <;> simp]
        exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_singleton _)) n
      exact ⟨⟨((0 : Fin 1 →₀ ℕ), n), hn⟩, (0, 0), Set.mem_singleton _, by simp⟩
  have hinf : (gradedFiber sharpnessZeroDegSubAddAction 0).Infinite := huniv ▸ Set.infinite_univ
  refine ⟨hinf, ?_⟩
  change (Nat.card (gradedFiber sharpnessZeroDegSubAddAction 0) : ℤ) = 0
  have : Infinite (gradedFiber sharpnessZeroDegSubAddAction 0) := hinf.to_subtype
  rw [Nat.card_eq_zero_of_infinite]; rfl

/-- Negative sharpness witness for the `0 < d` hypothesis in `isRational_hilbertSeriesFin_of_pos`:
when `d = 0`, `∀ i : Fin 0, 0 < p.1 i` holds vacuously for `p = (Fin.elim0, 1)`, yet the
degree-`Fin.elim0` fiber is infinite. -/
def sharpnessDimZeroSubAddAction :
    SubAddAction (AddSubmonoid.closure ({((Fin.elim0 : Fin 0 → ℕ), (1 : ℕ))} :
        Set ((Fin 0 → ℕ) × ℕ))) ((Fin 0 → ℕ) × ℕ) :=
  SubAddAction.closure _ {(Fin.elim0, 0)}

/-- In dimension `d = 0`, `∀ i : Fin 0, 0 < p.1 i` holds vacuously for `(Fin.elim0, 1)`, while the
unique graded fiber of `sharpnessDimZeroSubAddAction` is infinite. -/
theorem infinite_gradedFiberFin_sharpnessDimZero :
    (∀ p ∈ ({((Fin.elim0 : Fin 0 → ℕ), (1 : ℕ))} : Set ((Fin 0 → ℕ) × ℕ)),
      ∀ i : Fin 0, 0 < p.1 i) ∧
    (gradedFiberFin sharpnessDimZeroSubAddAction Fin.elim0).Infinite := by
  refine ⟨fun _ _ i ↦ Fin.elim0 i, ?_⟩
  have huniv : gradedFiberFin sharpnessDimZeroSubAddAction Fin.elim0 = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun n ↦ by
      rw [mem_gradedFiberFin_iff, sharpnessDimZeroSubAddAction,
        PaperLib.SubAddAction.mem_closure_iff]
      have hn : ((Fin.elim0 : Fin 0 → ℕ), n) ∈
          AddSubmonoid.closure ({((Fin.elim0 : Fin 0 → ℕ), (1 : ℕ))} : Set ((Fin 0 → ℕ) × ℕ)) := by
        rw [show ((Fin.elim0 : Fin 0 → ℕ), n) = n • ((Fin.elim0 : Fin 0 → ℕ), (1 : ℕ)) by
          exact Prod.ext (funext fun i ↦ Fin.elim0 i) (by simp)]
        exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_singleton _)) n
      exact ⟨⟨((Fin.elim0 : Fin 0 → ℕ), n), hn⟩, (Fin.elim0, 0), Set.mem_singleton _,
        Prod.ext (funext fun i ↦ Fin.elim0 i) (by simp)⟩
  rw [huniv]; exact Set.infinite_univ

end Witnesses

end MvPowerSeries

end
