module

public import PaperLib.CategoryTheory.ModularTensorExtension.G2CentralSpec
public import Mathlib.Algebra.Polynomial.Div

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# DVR Valuation Scaling, Tensor Base-Change, and Closed-Alcove Regularity

This module establishes the discrete valuation ring (DVR) machinery and base-change lemmas over
`ratFuncAt (g2RootOfUnity k) ⊆ RatFunc ℂ` needed to specialize the generic irreducible projectors
`g2IrredSubmod μ` to the root of unity $v_0 = e^{\pi i / (3(k + 4))}$ for every level $k \ge 1$:

- **DVR Uniformizer and Minimal-Order Scaling** (`Section 1`): `piPoly`, `piRat`, exact valuation
  factorization `ratFunc_eq_zpow_mul_unit`, nonnegativity lemma
  `zpow_mul_mem_ratFuncAt_imp_nonneg`, and minimal-order scaling
  `exists_scale_hasMatEntries_ne_zero` scaling any nonzero linear map over `RatFunc ℂ` into
  `ratFuncAt c` with nonzero reduction under `evalAt c`.
- **Tensor, Braiding, Mate, Drinfeld, and Trace Base-Change** (`Section 2`): specialization along
  `φ : R →+* F'` sending `v ↦ v'` for `g2WtProj`, `Finset.sum`, `G2LusModHom.tensor`,
  `braidLusHom`, `powMate`, `drinfeldPow`, `powLeftTrace`, `LinearMap.trace`, and `hopfLinkPow`.
- **Lagrange Interpolation & Closed-Alcove Regularity** (`Section 3`): using
  `g2Char_pair_inj_on_closedAlcove` and `G2CentralSpec`, proves
  `isotypic_hasMatEntries_of_sum_closedAlcove`, `g2IrredSubmod_hasMatEntries` for all `μ` with
  `g2LenNat μ ≤ k + 1`, and `submodTensorV_isotypic_hasMatEntries` for all `μ` with
  `g2LenNat μ ≤ k` and `ν ∈ g2PieriWeights μ`.
-/

@[expose] public section

namespace CategoryTheory

namespace G2Quantum

section TiltingSpec

open G2PowSubmod

/-! ### Local Unfolding Helpers for Imported Definitions -/

private lemma powLeftTrace_eq {F : Type*} [Field F] (v : Fˣ) {n : ℕ}
    (f : Module.End F (g2FundPowIdx n → F)) :
    powLeftTrace v f =
      ∑ a : g2FundPowIdx n,
        (v : F) ^ (2 * g2WeightForm3 (1, 1) (g2PowWt a)) * f (Pi.single a 1) a := rfl

private lemma hopfLinkPow_eq {F : Type} [Field F] {v : Fˣ}
    (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0) {m n : ℕ}
    (p : G2LusModHom v m m) (q : G2LusModHom v n n) :
    G2PowCat.hopfLinkPow (hv := hv) (hv2 := hv2) p q =
      powLeftTrace v
        ((braidLusHom hv hv2 n m).comp ((braidLusHom hv hv2 m n).comp (p.tensor q))).toFun := rfl

private lemma g2LenNat_eq (u : ℕ × ℕ) : g2LenNat u = u.1 + 2 * u.2 := rfl

private lemma g2PieriWeights_eq (μ : ℕ × ℕ) :
    g2PieriWeights μ =
      {(μ.1 + 1, μ.2)} ∪
        (if 1 ≤ μ.1 then {(μ.1 - 1, μ.2 + 1), (μ.1, μ.2), (μ.1 - 1, μ.2)} else ∅) ∪
        (if 2 ≤ μ.1 then {(μ.1 - 2, μ.2 + 1)} else ∅) ∪
        (if 1 ≤ μ.2 then {(μ.1 + 2, μ.2 - 1), (μ.1 + 1, μ.2 - 1)} else ∅) := rfl

private lemma g2IrredSubmod_eq_rec (μ : ℕ × ℕ) :
    g2IrredSubmod μ = g2IrredSubmodRec (g2LenNat μ) μ rfl := rfl

private lemma g2IrredSubmodRec_zero (μ : ℕ × ℕ) (hL : g2LenNat μ = 0) :
    g2IrredSubmodRec 0 μ hL = G2PowSubmod.top 0 := rfl

private lemma g2IrredSubmodRec_succ_pos {L : ℕ} {μ : ℕ × ℕ} (hL : g2LenNat μ = L + 1)
    (h1 : 1 ≤ μ.1) :
    g2IrredSubmodRec (L + 1) μ hL =
      (submodTensorV (g2IrredSubmodRec L (μ.1 - 1, μ.2) (by
        rw [g2LenNat_eq] at hL ⊢; omega))).isotypic μ := by
  change (if h : 1 ≤ μ.1 then _ else _) = _
  simp only [h1, ↓reduceDIte]

private lemma g2IrredSubmodRec_succ_zero {L : ℕ} {μ : ℕ × ℕ} (hL : g2LenNat μ = L + 1)
    (h0 : μ.1 = 0) :
    g2IrredSubmodRec (L + 1) μ hL =
      (submodTensorV (g2IrredSubmodRec L (1, μ.2 - 1) (by
        rw [g2LenNat_eq] at hL ⊢; omega))).isotypic μ := by
  have hn : ¬ (1 ≤ μ.1) := by omega
  change (if h : 1 ≤ μ.1 then _ else _) = _
  simp only [hn, ↓reduceDIte]

/-! ### 1. DVR Uniformizer and Minimal-Order Scaling in `RatFunc ℂ` -/

/-- Linear uniformizer polynomial `X - c` at `c : ℂ`. -/
noncomputable def piPoly (c : ℂ) : Polynomial ℂ :=
  Polynomial.X - Polynomial.C c

lemma piPoly_def (c : ℂ) : piPoly c = Polynomial.X - Polynomial.C c := rfl

lemma piPoly_ne_zero (c : ℂ) : piPoly c ≠ 0 :=
  Polynomial.X_sub_C_ne_zero c

/-- Rational function uniformizer `X - c` in `RatFunc ℂ`. -/
noncomputable def piRat (c : ℂ) : RatFunc ℂ :=
  algebraMap (Polynomial ℂ) (RatFunc ℂ) (piPoly c)

lemma piRat_def (c : ℂ) :
    piRat c = algebraMap (Polynomial ℂ) (RatFunc ℂ) (piPoly c) := rfl

lemma piRat_ne_zero (c : ℂ) : piRat c ≠ 0 := by
  rw [piRat_def]
  exact (map_ne_zero_iff (algebraMap (Polynomial ℂ) (RatFunc ℂ))
    (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ))).mpr (piPoly_ne_zero c)

lemma mem_ratFuncAt_piRat (c : ℂ) : piRat c ∈ ratFuncAt c :=
  mem_ratFuncAt_algebraMap c (piPoly c)

@[simp] lemma evalAt_piRat (c : ℂ) :
    evalAt c ⟨piRat c, mem_ratFuncAt_piRat c⟩ = 0 := by
  rw [show (⟨piRat c, mem_ratFuncAt_piRat c⟩ : ratFuncAt c) =
      ⟨algebraMap (Polynomial ℂ) (RatFunc ℂ) (piPoly c),
        mem_ratFuncAt_algebraMap c (piPoly c)⟩ from rfl,
    evalAt_algebraMap, piPoly_def]
  simp

lemma mem_ratFuncAt_piRat_zpow (c : ℂ) {e : ℤ} (he : 0 ≤ e) :
    piRat c ^ e ∈ ratFuncAt c := by
  have heq : piRat c ^ e = piRat c ^ e.toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg he]
  rw [heq]
  exact (ratFuncAt c).pow_mem (mem_ratFuncAt_piRat c) e.toNat

lemma evalAt_piRat_zpow_pos (c : ℂ) {e : ℤ} (he : 0 < e) :
    evalAt c ⟨piRat c ^ e, mem_ratFuncAt_piRat_zpow c (le_of_lt he)⟩ = 0 := by
  have hpos : 0 < e.toNat := by omega
  have heq : (⟨piRat c ^ e, mem_ratFuncAt_piRat_zpow c (le_of_lt he)⟩ : ratFuncAt c) =
      ⟨piRat c, mem_ratFuncAt_piRat c⟩ ^ e.toNat := by
    apply Subtype.ext
    change piRat c ^ e = piRat c ^ e.toNat
    rw [← zpow_natCast, Int.toNat_of_nonneg (le_of_lt he)]
  rw [heq, map_pow, evalAt_piRat, zero_pow (Nat.ne_of_gt hpos)]

/-- Valuation factorization in the DVR `ratFuncAt c`: every nonzero `x : RatFunc ℂ` factors as
`x = (X - c)^e * u` with `e : ℤ`, `u ∈ ratFuncAt c`, and `evalAt c u ≠ 0`. -/
theorem ratFunc_eq_zpow_mul_unit (c : ℂ) {x : RatFunc ℂ} (hx : x ≠ 0) :
    ∃ (e : ℤ) (u : RatFunc ℂ) (hu : u ∈ ratFuncAt c),
      evalAt c ⟨u, hu⟩ ≠ 0 ∧ x = piRat c ^ e * u := by
  have hnum0 : x.num ≠ 0 := by
    intro h0; exact hx (RatFunc.num_eq_zero_iff.mp h0)
  have hden0 : x.denom ≠ 0 := RatFunc.denom_ne_zero x
  obtain ⟨p, hp, hndp⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd x.num hnum0 c
  obtain ⟨q, hq, hndq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd x.denom hden0 c
  have hp_ne : p.eval c ≠ 0 := fun h0 ↦ hndp (Polynomial.dvd_iff_isRoot.mpr h0)
  have hq_ne : q.eval c ≠ 0 := fun h0 ↦ hndq (Polynomial.dvd_iff_isRoot.mpr h0)
  let a : ℕ := x.num.rootMultiplicity c
  let b : ℕ := x.denom.rootMultiplicity c
  let fp : RatFunc ℂ := algebraMap (Polynomial ℂ) (RatFunc ℂ) p
  let fq : RatFunc ℂ := algebraMap (Polynomial ℂ) (RatFunc ℂ) q
  have hfp : fp ∈ ratFuncAt c := mem_ratFuncAt_algebraMap c p
  have hfq : fq ∈ ratFuncAt c := mem_ratFuncAt_algebraMap c q
  have hfp_ev : evalAt c ⟨fp, hfp⟩ ≠ 0 := by
    simpa only [fp, evalAt_algebraMap] using hp_ne
  have hfq_ev : evalAt c ⟨fq, hfq⟩ ≠ 0 := by
    simpa only [fq, evalAt_algebraMap] using hq_ne
  have hfq_inv : fq⁻¹ ∈ ratFuncAt c := mem_ratFuncAt_inv hfq hfq_ev
  have hu : fp * fq⁻¹ ∈ ratFuncAt c := (ratFuncAt c).mul_mem hfp hfq_inv
  have hu_ev : evalAt c ⟨fp * fq⁻¹, hu⟩ ≠ 0 := by
    have heq : (⟨fp * fq⁻¹, hu⟩ : ratFuncAt c) = ⟨fp, hfp⟩ * ⟨fq⁻¹, hfq_inv⟩ := rfl
    rw [heq, map_mul, evalAt_inv hfq hfq_ev]
    exact mul_ne_zero hfp_ev (inv_ne_zero hfq_ev)
  refine ⟨(a : ℤ) - (b : ℤ), fp * fq⁻¹, hu, hu_ev, ?_⟩
  have hfq0 : fq ≠ 0 := by
    intro h0; apply hfq_ev
    have : (⟨fq, hfq⟩ : ratFuncAt c) = 0 := Subtype.ext h0
    rw [this, map_zero]
  have hpi0 : piRat c ≠ 0 := piRat_ne_zero c
  have hnum_map : algebraMap (Polynomial ℂ) (RatFunc ℂ) x.num = piRat c ^ a * fp := by
    conv_lhs => rw [hp]
    rw [map_mul, map_pow]; rfl
  have hden_map : algebraMap (Polynomial ℂ) (RatFunc ℂ) x.denom = piRat c ^ b * fq := by
    conv_lhs => rw [hq]
    rw [map_mul, map_pow]; rfl
  rw [← RatFunc.num_div_denom x, hnum_map, hden_map, zpow_sub₀ hpi0, zpow_natCast, zpow_natCast]
  field_simp [hpi0, hfq0]

/-- If `x ∈ ratFuncAt c` has `evalAt c x ≠ 0` and `(X - c)^a * x ∈ ratFuncAt c`, then `0 ≤ a`. -/
lemma zpow_mul_mem_ratFuncAt_imp_nonneg (c : ℂ) {a : ℤ} {x : RatFunc ℂ}
    (hx : x ∈ ratFuncAt c) (hx0 : evalAt c ⟨x, hx⟩ ≠ 0)
    (ha : piRat c ^ a * x ∈ ratFuncAt c) : 0 ≤ a := by
  by_contra hlt
  push Not at hlt
  have hneg : 0 < -a := by omega
  have hpi : piRat c ^ (-a) ∈ ratFuncAt c := mem_ratFuncAt_piRat_zpow c (le_of_lt hneg)
  have hprod : (⟨piRat c ^ (-a), hpi⟩ : ratFuncAt c) * ⟨piRat c ^ a * x, ha⟩ = ⟨x, hx⟩ := by
    apply Subtype.ext
    change piRat c ^ (-a) * (piRat c ^ a * x) = x
    rw [← mul_assoc, ← zpow_add₀ (piRat_ne_zero c), neg_add_cancel, zpow_zero, one_mul]
  have hev := congrArg (evalAt c) hprod
  rw [map_mul, evalAt_piRat_zpow_pos c hneg, zero_mul] at hev
  exact hx0 hev.symm

/-- Any nonzero linear map between finite-dimensional spaces over `RatFunc ℂ` can be scaled by an
integer power of the uniformizer `piRat c` so that all matrix entries lie in `ratFuncAt c` and its
reduction modulo `evalAt c` is nonzero. -/
theorem exists_scale_hasMatEntries_ne_zero (c : ℂ) {α β : Type*}
    [Fintype α] [DecidableEq α] [Finite β]
    {f : (α → RatFunc ℂ) →ₗ[RatFunc ℂ] (β → RatFunc ℂ)} (hf : f ≠ 0) :
    ∃ (e : ℤ) (hf' : HasMatEntries (ratFuncAt c) (piRat c ^ e • f)),
      mapMat (evalAt c) (piRat c ^ e • f) hf' ≠ 0 := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  let S : Finset (α × β) := Finset.univ.filter fun p ↦ f (Pi.single p.1 1) p.2 ≠ 0
  have hSne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hf
    refine linMap_ext_single fun a b ↦ ?_
    by_contra hne
    have hmem : (a, b) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty _ hmem
  let ord (p : α × β) : ℤ :=
    if h : f (Pi.single p.1 1) p.2 ≠ 0 then
      (ratFunc_eq_zpow_mul_unit c h).choose
    else 0
  obtain ⟨p₀, hp₀, hmin⟩ := Finset.exists_min_image S ord hSne
  let e : ℤ := -ord p₀
  have hf_mem : HasMatEntries (ratFuncAt c) (piRat c ^ e • f) := by
    intro a b
    rw [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h0 : f (Pi.single a 1) b = 0
    · rw [h0, mul_zero]; exact (ratFuncAt c).zero_mem
    · have hp_mem : (a, b) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
      have hle : ord p₀ ≤ ord (a, b) := hmin (a, b) hp_mem
      have hspec := (ratFunc_eq_zpow_mul_unit c h0).choose_spec
      set u := hspec.choose
      have hu_spec := hspec.choose_spec
      have hu : u ∈ ratFuncAt c := hu_spec.choose
      have hord : ord (a, b) = (ratFunc_eq_zpow_mul_unit c h0).choose := by
        dsimp only [ord]
        split_ifs with h
        · rfl
        · exact absurd h0 h
      have heq : f (Pi.single a 1) b = piRat c ^ ord (a, b) * u := by
        rw [hord]; exact hu_spec.choose_spec.2
      rw [heq, ← mul_assoc, ← zpow_add₀ (piRat_ne_zero c)]
      exact (ratFuncAt c).mul_mem (mem_ratFuncAt_piRat_zpow c (by dsimp only [e]; omega)) hu
  refine ⟨e, hf_mem, ?_⟩
  intro hzero
  have hp0_ne : f (Pi.single p₀.1 1) p₀.2 ≠ 0 := (Finset.mem_filter.mp hp₀).2
  have hspec := (ratFunc_eq_zpow_mul_unit c hp0_ne).choose_spec
  set u₀ := hspec.choose
  have hu0_spec := hspec.choose_spec
  have hu0 : u₀ ∈ ratFuncAt c := hu0_spec.choose
  have hu0_ev : evalAt c ⟨u₀, hu0⟩ ≠ 0 := hu0_spec.choose_spec.1
  have hord0 : ord p₀ = (ratFunc_eq_zpow_mul_unit c hp0_ne).choose := by
    dsimp only [ord]; split_ifs; rfl
  have heq0 : f (Pi.single p₀.1 1) p₀.2 = piRat c ^ ord p₀ * u₀ := by
    rw [hord0]; exact hu0_spec.choose_spec.2
  have hentry : (piRat c ^ e • f) (Pi.single p₀.1 1) p₀.2 = u₀ := by
    rw [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, heq0, ← mul_assoc,
      ← zpow_add₀ (piRat_ne_zero c)]
    dsimp only [e]
    rw [neg_add_cancel, zpow_zero, one_mul]
  have h0 := congrFun (congrArg (fun L ↦ L (Pi.single p₀.1 1)) hzero) p₀.2
  rw [mapMat_single, LinearMap.zero_apply, Pi.zero_apply] at h0
  have hsub : (⟨(piRat c ^ e • f) (Pi.single p₀.1 1) p₀.2, hf_mem p₀.1 p₀.2⟩ :
      ratFuncAt c) = ⟨u₀, hu0⟩ := Subtype.ext hentry
  rw [hsub] at h0
  exact hu0_ev h0

/-! ### 2. Tensor, Braiding, Mate, Drinfeld, and Trace Base-Change -/

lemma hasMatEntries_g2WtProj {F : Type*} [Field F] (R : Subring F) (n : ℕ) (μ : ℤ × ℤ) :
    HasMatEntries R (g2WtProj (F := F) n μ) := by
  intro a b
  rw [g2WtProj_apply]
  split_ifs
  · by_cases h : b = a
    · subst h; rw [Pi.single_eq_same]; exact R.one_mem
    · rw [Pi.single_eq_of_ne h]; exact R.zero_mem
  · exact R.zero_mem

lemma mapMat_g2WtProj {F F' : Type*} [Field F] [Field F'] {R : Subring F} (φ : R →+* F')
    (n : ℕ) (μ : ℤ × ℤ) :
    mapMat φ (g2WtProj (F := F) n μ) (hasMatEntries_g2WtProj R n μ) =
      g2WtProj (F := F') n μ := by
  refine mapMat_eq_of_entries φ _ _ _ fun a b ↦ ?_
  rw [g2WtProj_apply]
  by_cases hwt : g2PowWt b = μ
  · simp only [hwt, ↓reduceIte]
    by_cases hab : b = a
    · subst hab
      rw [show (⟨g2WtProj (F := F) n μ (Pi.single b 1) b,
          hasMatEntries_g2WtProj R n μ b b⟩ : R) = 1 from Subtype.ext (by simp [hwt]),
        map_one, Pi.single_eq_same]
    · rw [show (⟨g2WtProj (F := F) n μ (Pi.single a 1) b,
          hasMatEntries_g2WtProj R n μ a b⟩ : R) = 0 from
        Subtype.ext (by simp [hwt, Pi.single_eq_of_ne hab]), map_zero, Pi.single_eq_of_ne hab]
  · simp only [hwt, ↓reduceIte]
    rw [show (⟨g2WtProj (F := F) n μ (Pi.single a 1) b,
        hasMatEntries_g2WtProj R n μ a b⟩ : R) = 0 from Subtype.ext (by simp [hwt]), map_zero]

lemma hasMatEntries_sum {F : Type*} [Field F] {α β ι : Type*} [DecidableEq α]
    {R : Subring F} (s : Finset ι) (f : ι → (α → F) →ₗ[F] (β → F))
    (hf : ∀ i ∈ s, HasMatEntries R (f i)) :
    HasMatEntries R (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasMatEntries_zero (α := α) (β := β) R
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

lemma mapMat_sum {F F' : Type*} [Field F] [Field F'] {α β ι : Type*}
    [Fintype α] [DecidableEq α] [DecidableEq ι] {R : Subring F} (φ : R →+* F')
    (s : Finset ι) (f : ι → (α → F) →ₗ[F] (β → F))
    (hf : ∀ i ∈ s, HasMatEntries R (f i)) :
    mapMat φ (∑ i ∈ s, f i) (hasMatEntries_sum s f hf) =
      ∑ i ∈ s, if h : i ∈ s then mapMat φ (f i) (hf i h) else 0 := by
  refine linMap_ext_single fun a b ↦ ?_
  rw [mapMat_single]
  conv_rhs => rw [LinearMap.sum_apply, Finset.sum_apply]
  have hsub : (⟨(∑ i ∈ s, f i) (Pi.single a 1) b, hasMatEntries_sum s f hf a b⟩ : R) =
      ∑ i ∈ s, if h : i ∈ s then ⟨f i (Pi.single a 1) b, hf i h a b⟩ else 0 := by
    apply Subtype.ext
    change (∑ i ∈ s, f i) (Pi.single a 1) b = R.subtype _
    rw [map_sum, LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i hi ↦ by simp only [hi, ↓reduceDIte]; rfl
  rw [hsub, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp only [hi, ↓reduceDIte, mapMat_single]

lemma hasMatEntries_tensor {F : Type*} [Field F] {R : Subring F} {v : Fˣ}
    {m₁ n₁ m₂ n₂ : ℕ} {f : G2LusModHom v m₁ n₁} {g : G2LusModHom v m₂ n₂}
    (hf : HasMatEntries R f.toFun) (hg : HasMatEntries R g.toFun) :
    HasMatEntries R (f.tensor g).toFun :=
  (hasMatEntries_permLin R (g2SplitEquiv n₁ n₂).symm).comp
    ((hf.kronMap hg).comp (hasMatEntries_permLin R (g2SplitEquiv m₁ m₂)))

lemma mapMat_tensor {F F' : Type*} [Field F] [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} {v' : F'ˣ} (hv : (v : F) ∈ R) (hvi : (v : F)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hv⟩ = (v' : F'))
    {m₁ n₁ m₂ n₂ : ℕ} (f : G2LusModHom v m₁ n₁) (g : G2LusModHom v m₂ n₂)
    (hf : HasMatEntries R f.toFun) (hg : HasMatEntries R g.toFun) :
    (f.tensor g).mapMat φ hv hvi hφ (hasMatEntries_tensor hf hg) =
      (f.mapMat φ hv hvi hφ hf).tensor (g.mapMat φ hv hvi hφ hg) := by
  apply G2LusModHom.ext
  change mapMat φ
      (permLin (g2SplitEquiv n₁ n₂).symm ∘ₗ
        kronMap f.toFun g.toFun ∘ₗ permLin (g2SplitEquiv m₁ m₂))
      (hasMatEntries_tensor hf hg) = _
  rw [mapMat_comp φ (hasMatEntries_permLin R (g2SplitEquiv n₁ n₂).symm)
      ((hf.kronMap hg).comp (hasMatEntries_permLin R (g2SplitEquiv m₁ m₂))),
    mapMat_comp φ (hf.kronMap hg) (hasMatEntries_permLin R (g2SplitEquiv m₁ m₂)),
    mapMat_permLin, mapMat_permLin, mapMat_kronMap φ hf hg]
  rfl

lemma hasMatEntries_braidLusHom {F : Type*} [Field F] {R : Subring F} {v : Fˣ}
    (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R) (m n : ℕ) :
    HasMatEntries R (braidLusHom hv hv2 m n).toFun := by
  rw [braidLusHom_toFun]
  exact (hasMatEntries_permLin R (g2SplitEquiv n m).symm).comp
    (((g2Braiding_fundPow_laurent hv hv2 m n).of_le
      (laurentSubring_le_of_mem hvR hvInvR)).comp
      (hasMatEntries_permLin R (g2SplitEquiv m n)))

lemma mapMat_braidLusHom {F F' : Type*} [Field F] [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    {v' : F'ˣ} (hv' : ValidParam v') (hv2' : (v' : F') ^ 2 + 1 ≠ 0)
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hvR⟩ = (v' : F')) (m n : ℕ) :
    (braidLusHom hv hv2 m n).mapMat φ hvR hvInvR hφ
        (hasMatEntries_braidLusHom hv hv2 hvR hvInvR m n) =
      braidLusHom hv' hv2' m n := by
  apply G2LusModHom.ext
  rw [G2LusModHom.mapMat_toFun]
  have hB : HasMatEntries R
      (g2Braiding (g2FundPow v hv hv2 m) (g2FundPow v hv hv2 n) :
        (g2FundPowIdx m × g2FundPowIdx n → F) →ₗ[F] (g2FundPowIdx n × g2FundPowIdx m → F)) :=
    (g2Braiding_fundPow_laurent hv hv2 m n).of_le (laurentSubring_le_of_mem hvR hvInvR)
  have hP1 := hasMatEntries_permLin (F := F) R (g2SplitEquiv m n)
  have hP2 := hasMatEntries_permLin (F := F) R (g2SplitEquiv n m).symm
  have heq : (braidLusHom hv hv2 m n).toFun =
      permLin (g2SplitEquiv n m).symm ∘ₗ
        (g2Braiding (g2FundPow v hv hv2 m) (g2FundPow v hv hv2 n) :
          (g2FundPowIdx m × g2FundPowIdx n → F) →ₗ[F] (g2FundPowIdx n × g2FundPowIdx m → F)) ∘ₗ
        permLin (g2SplitEquiv m n) := braidLusHom_toFun hv hv2 m n
  refine (mapMat_congr φ _ (hP2.comp (hB.comp hP1)) heq).trans ?_
  refine (mapMat_comp φ hP2 (hB.comp hP1)).trans ?_
  refine (congrArg₂ LinearMap.comp (mapMat_permLin φ (g2SplitEquiv n m).symm)
    ((mapMat_comp φ hB hP1).trans (congrArg₂ LinearMap.comp
      (mapMat_g2Braiding_fundPow φ hv hv2 hv' hv2' hvR hvInvR hφ m n)
      (mapMat_permLin φ (g2SplitEquiv m n))))).trans ?_
  exact (braidLusHom_toFun hv' hv2' m n).symm

lemma evPowCoeff_mem {F : Type*} [Field F] {R : Subring F} {v : Fˣ}
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R) {n : ℕ} (q : g2FundPowIdx n) :
    evPowCoeff v q ∈ R := by
  have h := (evPowLin_laurent v n).of_le (laurentSubring_le_of_mem hvR hvInvR) (q, revPow n q) ()
  simpa [evPowLin_single] using h

lemma map_evPowCoeff {F F' : Type*} [Field F] [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} {v' : F'ˣ} (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hvR⟩ = (v' : F')) {n : ℕ} (q : g2FundPowIdx n) :
    φ ⟨evPowCoeff v q, evPowCoeff_mem hvR hvInvR q⟩ = evPowCoeff v' q := by
  have hm := congrFun (congrArg (fun L ↦ L (Pi.single (q, revPow n q) (1 : F')))
    (mapMat_evPowLin φ hvR hvInvR hφ n)) ()
  rw [mapMat_single] at hm
  have hsub : (⟨evPowLin v n (Pi.single (q, revPow n q) 1) (),
      (evPowLin_laurent v n).of_le (laurentSubring_le_of_mem hvR hvInvR) (q, revPow n q) ()⟩ :
      R) = ⟨evPowCoeff v q, evPowCoeff_mem hvR hvInvR q⟩ :=
    Subtype.ext (by simp [evPowLin_single])
  rw [hsub] at hm
  simpa [evPowLin_single] using hm

lemma coevPowCoeff_mem {F : Type*} [Field F] {R : Subring F} {v : Fˣ}
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R)
    (hv2InvR : ((v : F) ^ 2 + 1)⁻¹ ∈ R) {n : ℕ} (p : g2FundPowIdx n) :
    coevPowCoeff v p ∈ R := by
  have h := coevPowLin_hasMatEntries hvR hvInvR hv2InvR n () (p, revPow n p)
  simpa [coevPowLin_single] using h

lemma map_coevPowCoeff {F F' : Type*} [Field F] [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} {v' : F'ˣ} (hv2' : (v' : F') ^ 2 + 1 ≠ 0)
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R)
    (hv2InvR : ((v : F) ^ 2 + 1)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hvR⟩ = (v' : F')) {n : ℕ} (p : g2FundPowIdx n) :
    φ ⟨coevPowCoeff v p, coevPowCoeff_mem hvR hvInvR hv2InvR p⟩ = coevPowCoeff v' p := by
  have hm := congrFun (congrArg (fun L ↦ L (Pi.single () (1 : F')))
    (mapMat_coevPowLin φ hv2' hvR hvInvR hv2InvR hφ n)) (p, revPow n p)
  rw [mapMat_single] at hm
  have hsub : (⟨coevPowLin v n (Pi.single () 1) (p, revPow n p),
      coevPowLin_hasMatEntries hvR hvInvR hv2InvR n () (p, revPow n p)⟩ : R) =
      ⟨coevPowCoeff v p, coevPowCoeff_mem hvR hvInvR hv2InvR p⟩ :=
    Subtype.ext (by simp [coevPowLin_single])
  rw [hsub] at hm
  simpa [coevPowLin_single] using hm

lemma hasMatEntries_powMate {F : Type*} [Field F] {R : Subring F} {v : Fˣ}
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R)
    (hv2InvR : ((v : F) ^ 2 + 1)⁻¹ ∈ R) {m n : ℕ}
    {f : (g2FundPowIdx m → F) →ₗ[F] (g2FundPowIdx n → F)} (hf : HasMatEntries R f) :
    HasMatEntries R (powMate v f) := by
  intro q p
  rw [powMate_single]
  exact R.mul_mem (R.mul_mem (evPowCoeff_mem hvR hvInvR q)
    (coevPowCoeff_mem hvR hvInvR hv2InvR (revPow m p))) (hf (revPow m p) (revPow n q))

lemma mapMat_powMate {F F' : Type*} [Field F] [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} {v' : F'ˣ} (hv2' : (v' : F') ^ 2 + 1 ≠ 0)
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R)
    (hv2InvR : ((v : F) ^ 2 + 1)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hvR⟩ = (v' : F')) {m n : ℕ}
    (f : (g2FundPowIdx m → F) →ₗ[F] (g2FundPowIdx n → F)) (hf : HasMatEntries R f) :
    mapMat φ (powMate v f) (hasMatEntries_powMate hvR hvInvR hv2InvR hf) =
      powMate v' (mapMat φ f hf) := by
  refine mapMat_eq_of_entries φ _ _ _ fun q p ↦ ?_
  rw [powMate_single, mapMat_single]
  have hsub : (⟨powMate v f (Pi.single q 1) p,
      hasMatEntries_powMate hvR hvInvR hv2InvR hf q p⟩ : R) =
      ⟨evPowCoeff v q, evPowCoeff_mem hvR hvInvR q⟩ *
      ⟨coevPowCoeff v (revPow m p), coevPowCoeff_mem hvR hvInvR hv2InvR (revPow m p)⟩ *
      ⟨f (Pi.single (revPow m p) 1) (revPow n q), hf (revPow m p) (revPow n q)⟩ :=
    Subtype.ext (powMate_single v f q p)
  rw [hsub, map_mul, map_mul,
    map_evPowCoeff φ hvR hvInvR hφ q,
    map_coevPowCoeff φ hv2' hvR hvInvR hv2InvR hφ (revPow m p)]

lemma hasMatEntries_drinfeldPow {F : Type*} [Field F] {R : Subring F} {v : Fˣ}
    (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R)
    (hv2InvR : ((v : F) ^ 2 + 1)⁻¹ ∈ R) (n : ℕ) :
    HasMatEntries R (drinfeldPow hv hv2 n) := by
  intro a c
  rw [drinfeldPow_single]
  have hle := laurentSubring_le_of_mem hvR hvInvR
  have hcomp : HasMatEntries R
      (evPowLin v n ∘ₗ g2Braiding (g2FundPow v hv hv2 n) (g2FundPow v hv hv2 n)) :=
    ((evPowLin_laurent v n).of_le hle).comp ((g2Braiding_fundPow_laurent hv hv2 n n).of_le hle)
  exact R.mul_mem (coevPowCoeff_mem hvR hvInvR hv2InvR (revPow n c))
    (hcomp (a, revPow n c) ())

lemma mapMat_drinfeldPow {F F' : Type*} [Field F] [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    {v' : F'ˣ} (hv' : ValidParam v') (hv2' : (v' : F') ^ 2 + 1 ≠ 0)
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R)
    (hv2InvR : ((v : F) ^ 2 + 1)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hvR⟩ = (v' : F')) (n : ℕ) :
    mapMat φ (drinfeldPow hv hv2 n)
        (hasMatEntries_drinfeldPow hv hv2 hvR hvInvR hv2InvR n) =
      drinfeldPow hv' hv2' n := by
  have hle := laurentSubring_le_of_mem hvR hvInvR
  have hEv : HasMatEntries R (evPowLin v n) := (evPowLin_laurent v n).of_le hle
  have hBr : HasMatEntries R
      (g2Braiding (g2FundPow v hv hv2 n) (g2FundPow v hv hv2 n)) :=
    (g2Braiding_fundPow_laurent hv hv2 n n).of_le hle
  have hEvBr_map : mapMat φ
      (evPowLin v n ∘ₗ g2Braiding (g2FundPow v hv hv2 n) (g2FundPow v hv hv2 n))
      (hEv.comp hBr) =
      evPowLin v' n ∘ₗ g2Braiding (g2FundPow v' hv' hv2' n) (g2FundPow v' hv' hv2' n) := by
    rw [mapMat_comp φ hEv hBr, mapMat_evPowLin φ hvR hvInvR hφ n]
    exact congrArg (evPowLin v' n ∘ₗ ·)
      (mapMat_g2Braiding_fundPow φ hv hv2 hv' hv2' hvR hvInvR hφ n n)
  refine mapMat_eq_of_entries φ _ _ _ fun a c ↦ ?_
  rw [drinfeldPow_single]
  have hsub : (⟨drinfeldPow hv hv2 n (Pi.single a 1) c,
      hasMatEntries_drinfeldPow hv hv2 hvR hvInvR hv2InvR n a c⟩ : R) =
      ⟨coevPowCoeff v (revPow n c),
        coevPowCoeff_mem hvR hvInvR hv2InvR (revPow n c)⟩ *
      ⟨(evPowLin v n ∘ₗ g2Braiding (g2FundPow v hv hv2 n) (g2FundPow v hv hv2 n))
          (Pi.single (a, revPow n c) 1) (), (hEv.comp hBr) (a, revPow n c) ()⟩ :=
    Subtype.ext (drinfeldPow_single hv hv2 n a c)
  rw [hsub, map_mul, map_coevPowCoeff φ hv2' hvR hvInvR hv2InvR hφ (revPow n c)]
  congr 1
  have hm := congrFun (congrArg (fun L ↦ L (Pi.single (a, revPow n c) (1 : F'))) hEvBr_map) ()
  rw [mapMat_single] at hm
  exact hm.symm

lemma powLeftTrace_mem {F : Type*} [Field F] {R : Subring F} {v : Fˣ}
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R) {n : ℕ}
    {f : Module.End F (g2FundPowIdx n → F)} (hf : HasMatEntries R f) :
    powLeftTrace v f ∈ R := by
  rw [powLeftTrace_eq]
  refine R.sum_mem fun a _ ↦ R.mul_mem ?_ (hf a a)
  exact laurentSubring_le_of_mem hvR hvInvR (mem_laurentSubring_zpow v _)

lemma map_powLeftTrace {F F' : Type*} [Field F] [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} {v' : F'ˣ} (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hvR⟩ = (v' : F')) {n : ℕ}
    (f : Module.End F (g2FundPowIdx n → F)) (hf : HasMatEntries R f) :
    φ ⟨powLeftTrace v f, powLeftTrace_mem hvR hvInvR hf⟩ =
      powLeftTrace v' (mapMat φ f hf) := by
  have hle := laurentSubring_le_of_mem hvR hvInvR
  have hsub : (⟨powLeftTrace v f, powLeftTrace_mem hvR hvInvR hf⟩ : R) =
      ∑ a : g2FundPowIdx n,
        ⟨(v : F) ^ (2 * g2WeightForm3 (1, 1) (g2PowWt a)),
          hle (mem_laurentSubring_zpow v _)⟩ *
        ⟨f (Pi.single a 1) a, hf a a⟩ := by
    apply Subtype.ext
    change powLeftTrace v f = R.subtype _
    simp_rw [map_sum, map_mul]
    exact powLeftTrace_eq v f
  rw [hsub, map_sum, powLeftTrace_eq]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_mul, map_zpow_of_map_v φ hvR hvInvR hφ, mapMat_single]

lemma linearTrace_mem {F : Type*} [Field F] {R : Subring F} {n : ℕ}
    {f : Module.End F (g2FundPowIdx n → F)} (hf : HasMatEntries R f) :
    LinearMap.trace F (g2FundPowIdx n → F) f ∈ R := by
  have htr : LinearMap.trace F (g2FundPowIdx n → F) f =
      ∑ a : g2FundPowIdx n, f (Pi.single a 1) a := by
    rw [LinearMap.trace_eq_matrix_trace F (Pi.basisFun F (g2FundPowIdx n)) f]
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [LinearMap.toMatrix_apply, Pi.basisFun_apply]; rfl
  rw [htr]
  exact R.sum_mem fun a _ ↦ hf a a

lemma map_linearTrace {F F' : Type*} [Field F] [Field F'] {R : Subring F} (φ : R →+* F')
    {n : ℕ} (f : Module.End F (g2FundPowIdx n → F)) (hf : HasMatEntries R f) :
    φ ⟨LinearMap.trace F (g2FundPowIdx n → F) f, linearTrace_mem hf⟩ =
      LinearMap.trace F' (g2FundPowIdx n → F') (mapMat φ f hf) := by
  have htrF (g : Module.End F (g2FundPowIdx n → F)) :
      LinearMap.trace F (g2FundPowIdx n → F) g = ∑ a : g2FundPowIdx n, g (Pi.single a 1) a := by
    rw [LinearMap.trace_eq_matrix_trace F (Pi.basisFun F (g2FundPowIdx n)) g]
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [LinearMap.toMatrix_apply, Pi.basisFun_apply]; rfl
  have htrF' (g : Module.End F' (g2FundPowIdx n → F')) :
      LinearMap.trace F' (g2FundPowIdx n → F') g =
        ∑ a : g2FundPowIdx n, g (Pi.single a 1) a := by
    rw [LinearMap.trace_eq_matrix_trace F' (Pi.basisFun F' (g2FundPowIdx n)) g]
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [LinearMap.toMatrix_apply, Pi.basisFun_apply]; rfl
  have hsub : (⟨LinearMap.trace F (g2FundPowIdx n → F) f, linearTrace_mem hf⟩ : R) =
      ∑ a : g2FundPowIdx n, ⟨f (Pi.single a 1) a, hf a a⟩ := by
    apply Subtype.ext
    change LinearMap.trace F (g2FundPowIdx n → F) f = R.subtype _
    rw [map_sum]
    exact htrF f
  rw [hsub, map_sum, htrF']
  refine Finset.sum_congr rfl fun a _ ↦ (mapMat_single φ f hf a a).symm

lemma hopfLinkPow_mem {F : Type} [Field F] {R : Subring F} {v : Fˣ}
    (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R) {m n : ℕ}
    {p : G2LusModHom v m m} {q : G2LusModHom v n n}
    (hp : HasMatEntries R p.toFun) (hq : HasMatEntries R q.toFun) :
    G2PowCat.hopfLinkPow (hv := hv) (hv2 := hv2) p q ∈ R := by
  rw [hopfLinkPow_eq]
  exact powLeftTrace_mem hvR hvInvR
    ((hasMatEntries_braidLusHom hv hv2 hvR hvInvR n m).comp
      ((hasMatEntries_braidLusHom hv hv2 hvR hvInvR m n).comp
        (hasMatEntries_tensor hp hq)))

lemma map_hopfLinkPow {F F' : Type} [Field F] [Field F'] {R : Subring F} (φ : R →+* F')
    {v : Fˣ} (hv : ValidParam v) (hv2 : (v : F) ^ 2 + 1 ≠ 0)
    {v' : F'ˣ} (hv' : ValidParam v') (hv2' : (v' : F') ^ 2 + 1 ≠ 0)
    (hvR : (v : F) ∈ R) (hvInvR : (v : F)⁻¹ ∈ R)
    (hφ : φ ⟨(v : F), hvR⟩ = (v' : F')) {m n : ℕ}
    (p : G2LusModHom v m m) (q : G2LusModHom v n n)
    (hp : HasMatEntries R p.toFun) (hq : HasMatEntries R q.toFun) :
    φ ⟨G2PowCat.hopfLinkPow (hv := hv) (hv2 := hv2) p q,
        hopfLinkPow_mem hv hv2 hvR hvInvR hp hq⟩ =
      G2PowCat.hopfLinkPow (hv := hv') (hv2 := hv2')
        (p.mapMat φ hvR hvInvR hφ hp) (q.mapMat φ hvR hvInvR hφ hq) := by
  have hb1 := hasMatEntries_braidLusHom hv hv2 hvR hvInvR m n
  have hb2 := hasMatEntries_braidLusHom hv hv2 hvR hvInvR n m
  have ht := hasMatEntries_tensor hp hq
  have hcomp : HasMatEntries R
      ((braidLusHom hv hv2 n m).comp ((braidLusHom hv hv2 m n).comp (p.tensor q))).toFun :=
    hb2.comp (hb1.comp ht)
  have hsub : (⟨G2PowCat.hopfLinkPow (hv := hv) (hv2 := hv2) p q,
      hopfLinkPow_mem hv hv2 hvR hvInvR hp hq⟩ : R) =
      ⟨powLeftTrace v
        ((braidLusHom hv hv2 n m).comp ((braidLusHom hv hv2 m n).comp (p.tensor q))).toFun,
        powLeftTrace_mem hvR hvInvR hcomp⟩ := rfl
  rw [hsub, map_powLeftTrace φ hvR hvInvR hφ _ hcomp, hopfLinkPow_eq]
  congr 1
  have heq_f : ((braidLusHom hv hv2 n m).comp ((braidLusHom hv hv2 m n).comp (p.tensor q))).toFun =
      (braidLusHom hv hv2 n m).toFun ∘ₗ
        ((braidLusHom hv hv2 m n).toFun ∘ₗ (p.tensor q).toFun) := by
    rw [G2LusModHom.comp_toFun, G2LusModHom.comp_toFun]
  refine (mapMat_congr φ hcomp (hb2.comp (hb1.comp ht)) heq_f).trans ?_
  have hb1_eq := congrArg G2LusModHom.toFun
    (mapMat_braidLusHom φ hv hv2 hv' hv2' hvR hvInvR hφ m n)
  have hb2_eq := congrArg G2LusModHom.toFun
    (mapMat_braidLusHom φ hv hv2 hv' hv2' hvR hvInvR hφ n m)
  have ht_eq := congrArg G2LusModHom.toFun (mapMat_tensor φ hvR hvInvR hφ p q hp hq)
  simp only [G2LusModHom.mapMat_toFun] at hb1_eq hb2_eq ht_eq
  rw [mapMat_comp φ hb2 (hb1.comp ht), mapMat_comp φ hb1 ht, hb2_eq, hb1_eq, ht_eq]
  rw [G2LusModHom.comp_toFun, G2LusModHom.comp_toFun]

/-! ### 3. Lagrange Interpolation & Closed-Alcove Regularity -/

lemma g2LenNat_le_of_mem_pieri {μ ν : ℕ × ℕ} (hν : ν ∈ g2PieriWeights μ) :
    g2LenNat ν ≤ g2LenNat μ + 1 := by
  rw [g2PieriWeights_eq] at hν
  simp only [Finset.mem_union, Finset.mem_singleton] at hν
  rcases hν with ((h1 | h2) | h3) | h4
  · subst h1; rw [g2LenNat_eq, g2LenNat_eq]; omega
  · split_ifs at h2 with ha
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl | rfl <;> (simp only [g2LenNat_eq]; omega)
    · exact (Finset.notMem_empty _ h2).elim
  · split_ifs at h3 with ha
    · simp only [Finset.mem_singleton] at h3
      subst h3; simp only [g2LenNat_eq]; omega
    · exact (Finset.notMem_empty _ h3).elim
  · split_ifs at h4 with hb
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h4
      rcases h4 with rfl | rfl <;> (simp only [g2LenNat_eq]; omega)
    · exact (Finset.notMem_empty _ h4).elim

private lemma comp_sum_left_hom {F : Type*} [Field F] {v : Fˣ} {m n r : ℕ} {ι : Type*}
    (g : G2LusModHom v n r) (s : Finset ι) (f : ι → G2LusModHom v m n) :
    g.comp (∑ i ∈ s, f i) = ∑ i ∈ s, g.comp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    apply G2LusModHom.ext; refine LinearMap.ext fun x ↦ ?_
    simp [G2LusModHom.comp_toFun]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hadd : g.comp (f a + ∑ i ∈ s, f i) = g.comp (f a) + g.comp (∑ i ∈ s, f i) := by
      apply G2LusModHom.ext; refine LinearMap.ext fun x ↦ ?_
      change g.toFun ((f a).toFun x + (∑ i ∈ s, f i).toFun x) = _
      rw [map_add]; rfl
    rw [hadd, ih]

private lemma isotypic_char1_apply {n : ℕ} {U : G2PowSubmod n} {η : ℕ × ℕ}
    {x : g2FundPowIdx n → RatFunc ℂ} (hx : x ∈ (U.isotypic η).toSubmodule) :
    (g2Char1PowHom n).toFun x =
      g2Char1 (g2RatParam : RatFunc ℂ) ((η.1 : ℤ), (η.2 : ℤ)) • x :=
  sub_eq_zero.mp hx.1.2

private lemma isotypic_char2_apply {n : ℕ} {U : G2PowSubmod n} {η : ℕ × ℕ}
    {x : g2FundPowIdx n → RatFunc ℂ} (hx : x ∈ (U.isotypic η).toSubmodule) :
    (g2Char2PowHom n).toFun x =
      g2Char2 (g2RatParam : RatFunc ℂ) ((η.1 : ℤ), (η.2 : ℤ)) • x :=
  sub_eq_zero.mp hx.2

/-- Single Lagrange separation factor between `μ` and `γ ≠ μ` inside the closed alcove
`g2LenNat ≤ k + 1`: an endomorphism of `P_n` regular at `g2RootOfUnity k`, acting as `1` on
`isotypic μ`, `0` on `isotypic γ`, and by a scalar on every `isotypic η`. -/
private theorem exists_lagrange_factor (k : ℕ) (hk : 1 ≤ k) (n : ℕ) {μ γ : ℕ × ℕ}
    (hμ : g2LenNat μ ≤ k + 1) (hγ : g2LenNat γ ≤ k + 1) (hne : μ ≠ γ) :
    ∃ L : G2LusModHom g2RatParam n n,
      HasMatEntries (ratFuncAt (g2RootOfUnity k)) L.toFun ∧
      (∀ (U : G2PowSubmod n) (η : ℕ × ℕ) (x : g2FundPowIdx n → RatFunc ℂ),
        x ∈ (U.isotypic η).toSubmodule → ∃ s : RatFunc ℂ, L.toFun x = s • x) ∧
      (∀ (U : G2PowSubmod n) (x : g2FundPowIdx n → RatFunc ℂ),
        x ∈ (U.isotypic μ).toSubmodule → L.toFun x = x) ∧
      (∀ (U : G2PowSubmod n) (x : g2FundPowIdx n → RatFunc ℂ),
        x ∈ (U.isotypic γ).toSubmodule → L.toFun x = 0) := by
  let c := g2RootOfUnity k
  let c1μ := g2Char1 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ))
  let c1γ := g2Char1 (g2RatParam : RatFunc ℂ) ((γ.1 : ℤ), (γ.2 : ℤ))
  let c2μ := g2Char2 (g2RatParam : RatFunc ℂ) ((μ.1 : ℤ), (μ.2 : ℤ))
  let c2γ := g2Char2 (g2RatParam : RatFunc ℂ) ((γ.1 : ℤ), (γ.2 : ℤ))
  by_cases h1 : g2Char1 c ((μ.1 : ℤ), (μ.2 : ℤ)) ≠ g2Char1 c ((γ.1 : ℤ), (γ.2 : ℤ))
  · have hd_mem : c1μ - c1γ ∈ ratFuncAt c :=
      (ratFuncAt c).sub_mem (g2Char1_mem_ratFuncAt k _) (g2Char1_mem_ratFuncAt k _)
    have hd_ev : evalAt c ⟨c1μ - c1γ, hd_mem⟩ ≠ 0 := by
      have hsub : (⟨c1μ - c1γ, hd_mem⟩ : ratFuncAt c) =
          ⟨c1μ, g2Char1_mem_ratFuncAt k _⟩ - ⟨c1γ, g2Char1_mem_ratFuncAt k _⟩ := rfl
      rw [hsub, map_sub, evalAt_g2Char1, evalAt_g2Char1]
      exact sub_ne_zero.mpr h1
    have hd0 : c1μ - c1γ ≠ 0 := fun h0 ↦ hd_ev (by
      rw [show (⟨c1μ - c1γ, hd_mem⟩ : ratFuncAt c) = 0 from Subtype.ext h0, map_zero])
    let L : G2LusModHom g2RatParam n n :=
      (c1μ - c1γ)⁻¹ • (g2Char1PowHom n - c1γ • G2LusModHom.id g2RatParam n)
    refine ⟨L, ?_, ?_, ?_, ?_⟩
    · exact ((g2Char1PowHom_hasMatEntries k n).sub
        ((hasMatEntries_id _).smul (g2Char1_mem_ratFuncAt k _))).smul
        (mem_ratFuncAt_inv hd_mem hd_ev)
    · intro U η x hx
      refine ⟨(c1μ - c1γ)⁻¹ * (g2Char1 (g2RatParam : RatFunc ℂ) ((η.1 : ℤ), (η.2 : ℤ)) - c1γ), ?_⟩
      change (c1μ - c1γ)⁻¹ • ((g2Char1PowHom n).toFun x - c1γ • x) = _
      rw [isotypic_char1_apply hx, ← sub_smul, smul_smul]
    · intro U x hx
      change (c1μ - c1γ)⁻¹ • ((g2Char1PowHom n).toFun x - c1γ • x) = x
      rw [isotypic_char1_apply hx, ← sub_smul, smul_smul, inv_mul_cancel₀ hd0, one_smul]
    · intro U x hx
      change (c1μ - c1γ)⁻¹ • ((g2Char1PowHom n).toFun x - c1γ • x) = 0
      rw [isotypic_char1_apply hx, sub_self, smul_zero]
  · push Not at h1
    have h2 : g2Char2 c ((μ.1 : ℤ), (μ.2 : ℤ)) ≠ g2Char2 c ((γ.1 : ℤ), (γ.2 : ℤ)) := by
      intro h2eq
      exact hne (g2Char_pair_inj_on_closedAlcove k hμ hγ h1 h2eq)
    have hd_mem : c2μ - c2γ ∈ ratFuncAt c :=
      (ratFuncAt c).sub_mem (g2Char2_mem_ratFuncAt k _) (g2Char2_mem_ratFuncAt k _)
    have hd_ev : evalAt c ⟨c2μ - c2γ, hd_mem⟩ ≠ 0 := by
      have hsub : (⟨c2μ - c2γ, hd_mem⟩ : ratFuncAt c) =
          ⟨c2μ, g2Char2_mem_ratFuncAt k _⟩ - ⟨c2γ, g2Char2_mem_ratFuncAt k _⟩ := rfl
      rw [hsub, map_sub, evalAt_g2Char2, evalAt_g2Char2]
      exact sub_ne_zero.mpr h2
    have hd0 : c2μ - c2γ ≠ 0 := fun h0 ↦ hd_ev (by
      rw [show (⟨c2μ - c2γ, hd_mem⟩ : ratFuncAt c) = 0 from Subtype.ext h0, map_zero])
    let L : G2LusModHom g2RatParam n n :=
      (c2μ - c2γ)⁻¹ • (g2Char2PowHom n - c2γ • G2LusModHom.id g2RatParam n)
    refine ⟨L, ?_, ?_, ?_, ?_⟩
    · exact ((g2Char2PowHom_hasMatEntries k hk n).sub
        ((hasMatEntries_id _).smul (g2Char2_mem_ratFuncAt k _))).smul
        (mem_ratFuncAt_inv hd_mem hd_ev)
    · intro U η x hx
      refine ⟨(c2μ - c2γ)⁻¹ * (g2Char2 (g2RatParam : RatFunc ℂ) ((η.1 : ℤ), (η.2 : ℤ)) - c2γ), ?_⟩
      change (c2μ - c2γ)⁻¹ • ((g2Char2PowHom n).toFun x - c2γ • x) = _
      rw [isotypic_char2_apply hx, ← sub_smul, smul_smul]
    · intro U x hx
      change (c2μ - c2γ)⁻¹ • ((g2Char2PowHom n).toFun x - c2γ • x) = x
      rw [isotypic_char2_apply hx, ← sub_smul, smul_smul, inv_mul_cancel₀ hd0, one_smul]
    · intro U x hx
      change (c2μ - c2γ)⁻¹ • ((g2Char2PowHom n).toFun x - c2γ • x) = 0
      rw [isotypic_char2_apply hx, sub_self, smul_zero]

/-- Lagrange interpolation over `ratFuncAt (g2RootOfUnity k)`: if `U.proj` decomposes as a sum
of isotypic projectors over a set `S` inside the closed alcove `g2LenNat ≤ k + 1` and `U.proj`
is regular at `g2RootOfUnity k`, then each summand `(U.isotypic μ).proj` is regular at
`g2RootOfUnity k`. -/
theorem isotypic_hasMatEntries_of_sum_closedAlcove (k : ℕ) (hk : 1 ≤ k) {n : ℕ}
    {U : G2PowSubmod n} {S : Finset (ℕ × ℕ)} (hS : ∀ η ∈ S, g2LenNat η ≤ k + 1)
    (hsum : U.proj = ∑ η ∈ S, (U.isotypic η).proj)
    (hU : HasMatEntries (ratFuncAt (g2RootOfUnity k)) U.proj.toFun)
    {μ : ℕ × ℕ} (hμ : μ ∈ S) :
    HasMatEntries (ratFuncAt (g2RootOfUnity k)) (U.isotypic μ).proj.toFun := by
  classical
  have hbuild : ∀ (l : List (ℕ × ℕ)),
      (∀ γ ∈ l, g2LenNat γ ≤ k + 1 ∧ μ ≠ γ) →
      ∃ P : G2LusModHom g2RatParam n n,
        HasMatEntries (ratFuncAt (g2RootOfUnity k)) P.toFun ∧
        (∀ x, x ∈ (U.isotypic μ).toSubmodule → P.toFun x = x) ∧
        (∀ γ ∈ l, ∀ x, x ∈ (U.isotypic γ).toSubmodule → P.toFun x = 0) := by
    intro l hl
    induction l with
    | nil =>
      exact ⟨G2LusModHom.id g2RatParam n, hasMatEntries_id _,
        fun _ _ ↦ rfl, fun _ hmem ↦ (List.not_mem_nil hmem).elim⟩
    | cons a t ih =>
      have ha := hl a List.mem_cons_self
      obtain ⟨Pt, hPt_mat, hPt_μ, hPt_t⟩ :=
        ih fun γ hγ ↦ hl γ (List.mem_cons_of_mem a hγ)
      obtain ⟨La, hLa_mat, hLa_sc, hLa_μ, hLa_a⟩ :=
        exists_lagrange_factor k hk n (hS μ hμ) ha.1 ha.2
      refine ⟨Pt.comp La, hPt_mat.comp hLa_mat, ?_, ?_⟩
      · intro x hx
        rw [G2LusModHom.comp_toFun, LinearMap.comp_apply, hLa_μ U x hx, hPt_μ x hx]
      · intro γ hγ x hx
        rw [G2LusModHom.comp_toFun, LinearMap.comp_apply]
        rcases List.mem_cons.mp hγ with rfl | hγt
        · rw [hLa_a U x hx, map_zero]
        · obtain ⟨s, hs⟩ := hLa_sc U γ x hx
          rw [hs, map_smul, hPt_t γ hγt x hx, smul_zero]
  let l := (S.erase μ).toList
  have hl : ∀ γ ∈ l, g2LenNat γ ≤ k + 1 ∧ μ ≠ γ := by
    intro γ hγ
    have hm := Finset.mem_erase.mp (Finset.mem_toList.mp hγ)
    exact ⟨hS γ hm.2, hm.1.symm⟩
  obtain ⟨P, hP_mat, hP_μ, hP_other⟩ := hbuild l hl
  have hPU : P.comp U.proj = (U.isotypic μ).proj := by
    rw [hsum, comp_sum_left_hom]
    rw [Finset.sum_eq_single μ]
    · apply G2LusModHom.ext; refine LinearMap.ext fun y ↦ ?_
      rw [G2LusModHom.comp_toFun, LinearMap.comp_apply]
      exact hP_μ _ ((U.isotypic μ).proj_mem y)
    · intro η hη hne
      apply G2LusModHom.ext; refine LinearMap.ext fun y ↦ ?_
      rw [G2LusModHom.comp_toFun, LinearMap.comp_apply]
      have hηl : η ∈ l := Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨hne, hη⟩)
      exact hP_other η hηl _ ((U.isotypic η).proj_mem y)
    · intro hnm; exact (hnm hμ).elim
  rw [← hPU, G2LusModHom.comp_toFun]
  exact hP_mat.comp hU

private lemma g2IrredSubmodRec_hasMatEntries (k : ℕ) (hk : 1 ≤ k) :
    ∀ (L : ℕ), L ≤ k + 1 → ∀ (μ : ℕ × ℕ) (hL : g2LenNat μ = L),
      HasMatEntries (ratFuncAt (g2RootOfUnity k)) (g2IrredSubmodRec L μ hL).proj.toFun
  | 0, _, μ, hL => by
      rw [g2IrredSubmodRec_zero μ hL]
      have hid : (G2PowSubmod.top 0).proj = G2LusModHom.id g2RatParam 0 := by
        apply G2LusModHom.ext; refine LinearMap.ext fun x ↦ ?_
        exact (G2PowSubmod.top 0).proj_apply_mem trivial
      rw [hid]; exact hasMatEntries_id _
  | L + 1, hLk, μ, hL => by
      by_cases h1 : 1 ≤ μ.1
      · rw [g2IrredSubmodRec_succ_pos hL h1]
        let μ' : ℕ × ℕ := (μ.1 - 1, μ.2)
        have hL' : g2LenNat μ' = L := by dsimp only [μ']; rw [g2LenNat_eq] at hL ⊢; omega
        let U := g2IrredSubmodRec L μ' hL'
        have hU_mat : HasMatEntries (ratFuncAt (g2RootOfUnity k)) U.proj.toFun :=
          g2IrredSubmodRec_hasMatEntries k hk L (by omega) μ' hL'
        have hU_irred : IsHWIrred L μ' U := by
          cases hL'; exact g2IrredSubmod_isHWIrred μ'
        have hsum : (submodTensorV U).proj =
            ∑ η ∈ g2PieriWeights μ', ((submodTensorV U).isotypic η).proj := by
          rw [submodTensorV_proj]; exact submodTensorV_proj_eq_sum_pieri hU_irred
        have hS : ∀ η ∈ g2PieriWeights μ', g2LenNat η ≤ k + 1 := fun η hη ↦ by
          have := g2LenNat_le_of_mem_pieri hη; omega
        have hμ_mem : μ ∈ g2PieriWeights μ' := by
          rw [g2PieriWeights_eq]
          simp only [Finset.mem_union, Finset.mem_singleton]
          left; left; left
          exact Prod.ext (by dsimp only [μ']; omega) rfl
        have hten_mat : HasMatEntries (ratFuncAt (g2RootOfUnity k))
            (submodTensorV U).proj.toFun := by
          rw [submodTensorV_proj]
          exact hasMatEntries_tensor hU_mat (hasMatEntries_id _)
        exact isotypic_hasMatEntries_of_sum_closedAlcove k hk hS hsum hten_mat hμ_mem
      · have h0 : μ.1 = 0 := by omega
        have h2 : 1 ≤ μ.2 := by rw [g2LenNat_eq] at hL; omega
        rw [g2IrredSubmodRec_succ_zero hL h0]
        let μ' : ℕ × ℕ := (1, μ.2 - 1)
        have hL' : g2LenNat μ' = L := by dsimp only [μ']; rw [g2LenNat_eq] at hL ⊢; omega
        let U := g2IrredSubmodRec L μ' hL'
        have hU_mat : HasMatEntries (ratFuncAt (g2RootOfUnity k)) U.proj.toFun :=
          g2IrredSubmodRec_hasMatEntries k hk L (by omega) μ' hL'
        have hU_irred : IsHWIrred L μ' U := by
          cases hL'; exact g2IrredSubmod_isHWIrred μ'
        have hsum : (submodTensorV U).proj =
            ∑ η ∈ g2PieriWeights μ', ((submodTensorV U).isotypic η).proj := by
          rw [submodTensorV_proj]; exact submodTensorV_proj_eq_sum_pieri hU_irred
        have hS : ∀ η ∈ g2PieriWeights μ', g2LenNat η ≤ k + 1 := fun η hη ↦ by
          have := g2LenNat_le_of_mem_pieri hη; omega
        have hμ_mem : μ ∈ g2PieriWeights μ' := by
          rw [g2PieriWeights_eq]
          simp only [Finset.mem_union, Finset.mem_singleton]
          left; left; right
          have h1' : 1 ≤ μ'.1 := le_refl 1
          simp only [h1', ↓reduceIte, Finset.mem_insert, Finset.mem_singleton]
          left
          exact Prod.ext (by dsimp only [μ']; omega) (by dsimp only [μ']; omega)
        have hten_mat : HasMatEntries (ratFuncAt (g2RootOfUnity k))
            (submodTensorV U).proj.toFun := by
          rw [submodTensorV_proj]
          exact hasMatEntries_tensor hU_mat (hasMatEntries_id _)
        exact isotypic_hasMatEntries_of_sum_closedAlcove k hk hS hsum hten_mat hμ_mem

/-- Every canonical irreducible projector `(g2IrredSubmod μ).proj` inside the closed alcove
`g2LenNat μ ≤ k + 1` has all matrix entries regular at `g2RootOfUnity k`. -/
theorem g2IrredSubmod_hasMatEntries (k : ℕ) (hk : 1 ≤ k) (μ : ℕ × ℕ)
    (hμ : g2LenNat μ ≤ k + 1) :
    HasMatEntries (ratFuncAt (g2RootOfUnity k)) (g2IrredSubmod μ).proj.toFun := by
  rw [g2IrredSubmod_eq_rec]
  exact g2IrredSubmodRec_hasMatEntries k hk (g2LenNat μ) hμ μ rfl

/-- For every `μ` in the open/alcove range `g2LenNat μ ≤ k` and every Pieri summand
`ν ∈ g2PieriWeights μ`, the isotypic projector `((submodTensorV (g2IrredSubmod μ)).isotypic ν).proj`
has all matrix entries regular at `g2RootOfUnity k`. -/
theorem submodTensorV_isotypic_hasMatEntries (k : ℕ) (hk : 1 ≤ k) (μ : ℕ × ℕ)
    (hμ : g2LenNat μ ≤ k) {ν : ℕ × ℕ} (hν : ν ∈ g2PieriWeights μ) :
    HasMatEntries (ratFuncAt (g2RootOfUnity k))
      ((submodTensorV (g2IrredSubmod μ)).isotypic ν).proj.toFun := by
  have hU_mat := g2IrredSubmod_hasMatEntries k hk μ (by omega)
  have hU_irred := g2IrredSubmod_isHWIrred μ
  have hsum : (submodTensorV (g2IrredSubmod μ)).proj =
      ∑ η ∈ g2PieriWeights μ, ((submodTensorV (g2IrredSubmod μ)).isotypic η).proj := by
    rw [submodTensorV_proj]; exact submodTensorV_proj_eq_sum_pieri hU_irred
  have hS : ∀ η ∈ g2PieriWeights μ, g2LenNat η ≤ k + 1 := fun η hη ↦ by
    have := g2LenNat_le_of_mem_pieri hη; omega
  have hten_mat : HasMatEntries (ratFuncAt (g2RootOfUnity k))
      (submodTensorV (g2IrredSubmod μ)).proj.toFun := by
    rw [submodTensorV_proj]
    exact hasMatEntries_tensor hU_mat (hasMatEntries_id _)
  exact isotypic_hasMatEntries_of_sum_closedAlcove k hk hS hsum hten_mat hν

end TiltingSpec

end G2Quantum

end CategoryTheory
