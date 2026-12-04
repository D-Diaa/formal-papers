module

public import PaperLib.NumberTheory.Automorphic.WaldspurgerToric.ArchimedeanQuatSym
public import Mathlib.LinearAlgebra.Finsupp.LSum

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Archimedean Discrete Series Harish-Chandra Module and Saito-Tunnell Weight Dichotomy

Split $(\mathfrak{gl}_2(\mathbb{C}), \mathrm{SO}(2))$ Harish-Chandra half and unified Archimedean
Saito-Tunnell multiplicity-one dichotomy for weight-$2k$ ($k \ge 1$) modular forms over
$(\mathbb{R}, \mathbb{C})$:
* **Infinite-dimensional split discrete series $\mathcal{D}_{2k}$**: the Harish-Chandra module
  `DiscreteSeriesHC k` on basis $v_{2m}$ ($|m| \ge k$), genuine infinite-dimensionality, genuine
  `CartanTorus` action $t \cdot v_{2m} = (t / \bar{t})^m v_{2m}$, central $\mathbb{R}^\times$
  triviality, Weyl reflection involution $w_0$, $\mathfrak{sl}_2(\mathbb{C})$ Lie operators
  `sl2H`, `sl2Raise`, `sl2Lower` with exact bracket relations and lowest/highest-weight
  annihilation, and constant Casimir eigenvalue $4k(k - 1)$;
* **Split toric Hom-space dichotomy**: $\dim_{\mathbb{C}} \mathrm{SplitDiscreteToricHom}(k, m) = 0$
  for $|m| < k$ and $1$ for $|m| \ge k$;
* **Unified Archimedean Saito-Tunnell theorem**: exact multiplicity-one sum
  $\dim_{\mathbb{C}} \mathrm{QuatToricHom}(k, m) +
   \dim_{\mathbb{C}} \mathrm{SplitDiscreteToricHom}(k, m) = 1$ for $k \ge 1$ and $m \in \mathbb{Z}$,
  exclusive-or nontriviality, concrete low-weight witnesses, and simultaneous odd-character
  central-character vanishing on both sides.
-/

@[expose] public noncomputable section

open Complex BigOperators
open scoped Matrix Quaternion

namespace Automorphic.ArchimedeanToric

/-! ### 1. Infinite-dimensional split discrete series `(𝔤𝔩₂(ℂ), SO(2))`-module `𝒟_{2k}` -/

/-- Index subtype $\{m \in \mathbb{Z} \mid k \le |m|\}$ of $\mathrm{SO}(2)$-weights $2m$ in
$\mathcal{D}_{2k}$. -/
abbrev DiscreteWeightIdx (k : ℕ) : Type :=
  {m : ℤ // k ≤ m.natAbs}

/-- Infinite-dimensional Harish-Chandra $(\mathfrak{gl}_2(\mathbb{C}), \mathrm{SO}(2))$-module
$\mathcal{D}_{2k}$ of the weight-$2k$ discrete series of $\mathrm{PGL}_2(\mathbb{R})$. -/
@[ext]
structure DiscreteSeriesHC (k : ℕ) where
  /-- Finitely supported coefficient function on `DiscreteWeightIdx k`. -/
  toFinsupp : DiscreteWeightIdx k →₀ ℂ

/-- Additive group structure on `DiscreteSeriesHC k`. -/
instance instAddCommGroupDiscreteSeriesHC (k) : AddCommGroup (DiscreteSeriesHC k) where
  zero := ⟨0⟩
  add v w := ⟨v.toFinsupp + w.toFinsupp⟩
  neg v := ⟨-v.toFinsupp⟩
  sub v w := ⟨v.toFinsupp - w.toFinsupp⟩
  nsmul n v := ⟨n • v.toFinsupp⟩
  zsmul n v := ⟨n • v.toFinsupp⟩
  add_assoc _ _ _ := DiscreteSeriesHC.ext (add_assoc _ _ _)
  zero_add _ := DiscreteSeriesHC.ext (zero_add _)
  add_zero _ := DiscreteSeriesHC.ext (add_zero _)
  nsmul_zero _ := DiscreteSeriesHC.ext (zero_smul ℕ _)
  nsmul_succ n v := DiscreteSeriesHC.ext (succ_nsmul v.toFinsupp n)
  sub_eq_add_neg _ _ := DiscreteSeriesHC.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := DiscreteSeriesHC.ext (zero_smul ℤ _)
  zsmul_succ' n v := DiscreteSeriesHC.ext (SubNegMonoid.zsmul_succ' n v.toFinsupp)
  zsmul_neg' n v := DiscreteSeriesHC.ext (SubNegMonoid.zsmul_neg' n v.toFinsupp)
  neg_add_cancel _ := DiscreteSeriesHC.ext (neg_add_cancel _)
  add_comm _ _ := DiscreteSeriesHC.ext (add_comm _ _)

/-- Complex vector space structure on `DiscreteSeriesHC k`. -/
instance instModuleDiscreteSeriesHC (k) : Module ℂ (DiscreteSeriesHC k) where
  smul c v := ⟨c • v.toFinsupp⟩
  one_smul _ := DiscreteSeriesHC.ext (one_smul ℂ _)
  mul_smul _ _ _ := DiscreteSeriesHC.ext (mul_smul _ _ _)
  smul_zero _ := DiscreteSeriesHC.ext (smul_zero _)
  smul_add _ _ _ := DiscreteSeriesHC.ext (smul_add _ _ _)
  add_smul _ _ _ := DiscreteSeriesHC.ext (add_smul _ _ _)
  zero_smul _ := DiscreteSeriesHC.ext (zero_smul ℂ _)

/-- Underlying `Finsupp` of `0 : DiscreteSeriesHC k`. -/
@[simp]
theorem discreteSeriesHC_zero_toFinsupp (k : ℕ) : (0 : DiscreteSeriesHC k).toFinsupp = 0 := rfl

/-- Underlying `Finsupp` of `v + w` in `DiscreteSeriesHC k`. -/
@[simp]
theorem discreteSeriesHC_add_toFinsupp {k : ℕ} (v w : DiscreteSeriesHC k) :
    (v + w).toFinsupp = v.toFinsupp + w.toFinsupp := rfl

/-- Underlying `Finsupp` of `c • v` in `DiscreteSeriesHC k`. -/
@[simp]
theorem discreteSeriesHC_smul_toFinsupp {k : ℕ} (c : ℂ) (v : DiscreteSeriesHC k) :
    (c • v).toFinsupp = c • v.toFinsupp := rfl

/-- Linear equivalence `DiscreteSeriesHC k ≃ₗ[ℂ] (DiscreteWeightIdx k →₀ ℂ)`. -/
def discreteSeriesFinsuppEquiv (k : ℕ) :
    DiscreteSeriesHC k ≃ₗ[ℂ] (DiscreteWeightIdx k →₀ ℂ) where
  toFun := DiscreteSeriesHC.toFinsupp
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Weight-$2m$ basis vector $v_{2m}$ in `DiscreteSeriesHC k`. -/
def weightBasis (k : ℕ) (idx : DiscreteWeightIdx k) : DiscreteSeriesHC k :=
  ⟨Finsupp.single idx 1⟩

/-- Coordinate linear form $v \mapsto v_{2m}$ on `DiscreteSeriesHC k`. -/
def discreteCoordLM (k : ℕ) (idx : DiscreteWeightIdx k) : DiscreteSeriesHC k →ₗ[ℂ] ℂ where
  toFun v := v.toFinsupp idx
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coordinate evaluation of `discreteCoordLM` on `weightBasis`. -/
@[simp]
theorem discreteCoordLM_weightBasis (k : ℕ) (idx₀ idx : DiscreteWeightIdx k) :
    discreteCoordLM k idx₀ (weightBasis k idx) = if idx = idx₀ then 1 else 0 := by
  change (Finsupp.single idx (1 : ℂ)) idx₀ = if idx = idx₀ then 1 else 0
  by_cases h : idx = idx₀
  · subst h
    simp
  · simp [Finsupp.single_eq_of_ne (Ne.symm h), h]

/-- Lowest-weight holomorphic vector $v_{2k} \in \mathcal{D}_{2k}$. -/
def lowestHolomorphicVec (k : ℕ) : DiscreteSeriesHC k :=
  weightBasis k ⟨(k : ℤ), by simp⟩

/-- Highest-weight antiholomorphic vector $v_{-2k} \in \mathcal{D}_{2k}$. -/
def highestAntiholomorphicVec (k : ℕ) : DiscreteSeriesHC k :=
  weightBasis k ⟨-(k : ℤ), by simp⟩

/-- Genuine infinite-dimensionality of `DiscreteSeriesHC k` over $\mathbb{C}$. -/
theorem not_finiteDimensional_discreteSeriesHC (k : ℕ) :
    ¬ FiniteDimensional ℂ (DiscreteSeriesHC k) := by
  let fam : ℕ → DiscreteSeriesHC k := fun n => weightBasis k ⟨((k + n : ℕ) : ℤ), by omega⟩
  have hli : LinearIndependent ℂ fam := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    let idx_i : DiscreteWeightIdx k := ⟨((k + i : ℕ) : ℤ), by omega⟩
    have heval := congrArg (discreteCoordLM k idx_i) hsum
    rw [map_zero, map_sum] at heval
    simp only [LinearMap.map_smul, smul_eq_mul, fam, discreteCoordLM_weightBasis] at heval
    rw [Finset.sum_eq_single i] at heval
    · simpa [idx_i] using heval
    · intro b _ hbi
      simp only [mul_ite, mul_one, mul_zero, ite_eq_right_iff]
      intro heq
      have hv := congrArg Subtype.val heq
      simp only [idx_i] at hv
      exact absurd (by omega : b = i) hbi
    · exact fun his => absurd hi his
  exact fun _ => @not_finite ℕ _ hli.finite

/-- Lift a basis assignment on `DiscreteWeightIdx k` to a linear endomorphism of
`DiscreteSeriesHC k`. -/
def discreteLiftLM {k : ℕ} (f : DiscreteWeightIdx k → DiscreteSeriesHC k) :
    DiscreteSeriesHC k →ₗ[ℂ] DiscreteSeriesHC k :=
  (Finsupp.lsum ℂ (fun idx => LinearMap.toSpanSingleton ℂ (DiscreteSeriesHC k) (f idx))).comp
    (discreteSeriesFinsuppEquiv k).toLinearMap

/-- `discreteLiftLM f` evaluates to `f idx` on `weightBasis k idx`. -/
@[simp]
theorem discreteLiftLM_weightBasis {k : ℕ} (f : DiscreteWeightIdx k → DiscreteSeriesHC k)
    (idx : DiscreteWeightIdx k) :
    discreteLiftLM f (weightBasis k idx) = f idx := by
  simp [discreteLiftLM, weightBasis, discreteSeriesFinsuppEquiv]

/-- Extensionality of $\mathbb{C}$-linear maps out of `DiscreteSeriesHC k` on `weightBasis k`. -/
theorem discreteSeriesHC_hom_ext {k : ℕ} {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {φ ψ : DiscreteSeriesHC k →ₗ[ℂ] M}
    (h : ∀ idx : DiscreteWeightIdx k, φ (weightBasis k idx) = ψ (weightBasis k idx)) :
    φ = ψ := by
  have heq : φ.comp (discreteSeriesFinsuppEquiv k).symm.toLinearMap =
      ψ.comp (discreteSeriesFinsuppEquiv k).symm.toLinearMap := by
    apply Finsupp.lhom_ext'
    intro idx
    ext
    simpa [discreteSeriesFinsuppEquiv, weightBasis] using h idx
  ext v
  exact congrArg (fun L : (DiscreteWeightIdx k →₀ ℂ) →ₗ[ℂ] M => L v.toFinsupp) heq

/-- Linear endomorphism representing the torus action of $z \in \mathbb{C}^\times$ on
`DiscreteSeriesHC k`. -/
def discreteTorusLM (k : ℕ) (z : ℂˣ) : DiscreteSeriesHC k →ₗ[ℂ] DiscreteSeriesHC k :=
  discreteLiftLM (fun idx => torusPhase z idx.val • weightBasis k idx)

/-- Identity torus element $1 \in \mathbb{C}^\times$ acts as `LinearMap.id`. -/
@[simp]
theorem discreteTorusLM_one (k : ℕ) : discreteTorusLM k 1 = LinearMap.id := by
  apply discreteSeriesHC_hom_ext
  intro idx
  simp [discreteTorusLM]

/-- Multiplicativity `discreteTorusLM k (z₁ * z₂) = (discreteTorusLM k z₁).comp ...`. -/
theorem discreteTorusLM_mul (k : ℕ) (z₁ z₂ : ℂˣ) :
    discreteTorusLM k (z₁ * z₂) = (discreteTorusLM k z₁).comp (discreteTorusLM k z₂) := by
  apply discreteSeriesHC_hom_ext
  intro idx
  simp only [discreteTorusLM, LinearMap.comp_apply, discreteLiftLM_weightBasis,
    LinearMap.map_smul, torusPhase_mul, smul_smul]
  rw [mul_comm]

/-- Genuine left multiplicative group action of `CartanTorus` on `DiscreteSeriesHC k`. -/
instance instMulActionTorAct (k) : MulAction CartanTorus (DiscreteSeriesHC k) where
  smul t v := discreteTorusLM k t.val v
  one_smul v := congrArg (fun L => L v) (discreteTorusLM_one k)
  mul_smul t₁ t₂ v := congrArg (fun L => L v) (discreteTorusLM_mul k t₁.val t₂.val)

/-- Definitional bridge `t • v = discreteTorusLM k t.val v` on `DiscreteSeriesHC k`. -/
theorem discreteSeriesHC_torus_smul_def {k : ℕ} (t : CartanTorus) (v : DiscreteSeriesHC k) :
    t • v = discreteTorusLM k t.val v := rfl

/-- Distributive `CartanTorus`-action on `DiscreteSeriesHC k`. -/
instance instDistribTorAct (k) : DistribMulAction CartanTorus (DiscreteSeriesHC k) where
  smul_zero t := map_zero (discreteTorusLM k t.val)
  smul_add t v w := map_add (discreteTorusLM k t.val) v w

/-- $\mathbb{C}$-linearity of the `CartanTorus`-action on `DiscreteSeriesHC k`. -/
instance instSMulCommTorAct (k) : SMulCommClass CartanTorus ℂ (DiscreteSeriesHC k) where
  smul_comm t c v := by
    change discreteTorusLM k t.val (c • v) = c • discreteTorusLM k t.val v
    exact map_smul (discreteTorusLM k t.val) c v

/-- Action of $t \in \mathrm{CartanTorus}$ on `weightBasis k idx` scales by
`torusPhase t.val idx.val`. -/
theorem cartanTorus_smul_weightBasis {k : ℕ} (t : CartanTorus) (idx : DiscreteWeightIdx k) :
    t • weightBasis k idx = torusPhase t.val idx.val • weightBasis k idx := by
  rw [discreteSeriesHC_torus_smul_def, discreteTorusLM, discreteLiftLM_weightBasis]

/-- Central $\mathbb{R}^\times$-triviality on `DiscreteSeriesHC k`. -/
theorem realToComplexUnit_smul_discreteSeriesHC {k : ℕ} (r : ℝˣ) (v : DiscreteSeriesHC k) :
    (⟨realToComplexUnit r⟩ : CartanTorus) • v = v := by
  rw [discreteSeriesHC_torus_smul_def]
  have hid : discreteTorusLM k (realToComplexUnit r) = LinearMap.id := by
    apply discreteSeriesHC_hom_ext
    intro idx
    simp [discreteTorusLM]
  rw [hid, LinearMap.id_apply]

/-- Weyl reflection involution $w_0(v_{2m}) = (-1)^k v_{-2m}$ on `DiscreteSeriesHC k`. -/
def weylReflect (k : ℕ) : DiscreteSeriesHC k →ₗ[ℂ] DiscreteSeriesHC k :=
  discreteLiftLM (fun idx =>
    ((-1 : ℂ) ^ k) • weightBasis k ⟨-idx.val, by simpa using idx.prop⟩)

/-- `weylReflect k` is an involution ($w_0^2 = \mathrm{id}$). -/
@[simp]
theorem weylReflect_weylReflect {k : ℕ} (v : DiscreteSeriesHC k) :
    weylReflect k (weylReflect k v) = v := by
  have hcomp : (weylReflect k).comp (weylReflect k) = LinearMap.id := by
    apply discreteSeriesHC_hom_ext
    intro idx
    simp only [LinearMap.comp_apply, weylReflect, discreteLiftLM_weightBasis, LinearMap.map_smul,
      smul_smul, neg_neg, LinearMap.id_apply]
    have hpow : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [hpow, one_smul]
  exact congrArg (fun L => L v) hcomp

/-- Weyl equivariance $w_0(t \cdot v) = t^{-1} \cdot w_0(v)$ for $t \in \mathrm{CartanTorus}$. -/
theorem weylReflect_smul {k : ℕ} (t : CartanTorus) (v : DiscreteSeriesHC k) :
    weylReflect k (t • v) = t⁻¹ • weylReflect k v := by
  rw [discreteSeriesHC_torus_smul_def, discreteSeriesHC_torus_smul_def, cartanTorus_inv_val]
  have heq : (weylReflect k).comp (discreteTorusLM k t.val) =
      (discreteTorusLM k t.val⁻¹).comp (weylReflect k) := by
    apply discreteSeriesHC_hom_ext
    intro idx
    simp only [LinearMap.comp_apply, discreteTorusLM, weylReflect, discreteLiftLM_weightBasis,
      LinearMap.map_smul, smul_smul, torusPhase_inv, neg_neg, mul_comm]
  exact congrArg (fun L => L v) heq

/-- Cartan operator $H(v_{2m}) = 2m\,v_{2m}$ of $\mathfrak{sl}_2(\mathbb{C})$ on
`DiscreteSeriesHC k`. -/
def sl2H (k : ℕ) : DiscreteSeriesHC k →ₗ[ℂ] DiscreteSeriesHC k :=
  discreteLiftLM (fun idx => (2 * (idx.val : ℂ)) • weightBasis k idx)

/-- Raising operator $R_+(v_{2m}) = (m + k)\,v_{2(m + 1)}$ of $\mathfrak{sl}_2(\mathbb{C})$ on
`DiscreteSeriesHC k`, vanishing automatically at $m = -k$. -/
def sl2Raise (k : ℕ) : DiscreteSeriesHC k →ₗ[ℂ] DiscreteSeriesHC k :=
  discreteLiftLM (fun idx =>
    if h : k ≤ (idx.val + 1).natAbs then
      ((idx.val + (k : ℤ) : ℤ) : ℂ) • weightBasis k ⟨idx.val + 1, h⟩
    else 0)

/-- Lowering operator $R_-(v_{2m}) = (k - m)\,v_{2(m - 1)}$ of $\mathfrak{sl}_2(\mathbb{C})$ on
`DiscreteSeriesHC k`, vanishing automatically at $m = k$. -/
def sl2Lower (k : ℕ) : DiscreteSeriesHC k →ₗ[ℂ] DiscreteSeriesHC k :=
  discreteLiftLM (fun idx =>
    if h : k ≤ (idx.val - 1).natAbs then
      (((k : ℤ) - idx.val : ℤ) : ℂ) • weightBasis k ⟨idx.val - 1, h⟩
    else 0)

/-- Casimir operator $\Omega = H^2 + 2(R_+ R_- + R_- R_+)$ on `DiscreteSeriesHC k`. -/
def sl2Casimir (k : ℕ) : DiscreteSeriesHC k →ₗ[ℂ] DiscreteSeriesHC k :=
  (sl2H k).comp (sl2H k) +
    (2 : ℂ) • ((sl2Raise k).comp (sl2Lower k) + (sl2Lower k).comp (sl2Raise k))

/-- Lowest-weight annihilation $R_-(v_{2k}) = 0$. -/
@[simp]
theorem sl2Lower_lowestHolomorphicVec (k : ℕ) :
    sl2Lower k (lowestHolomorphicVec k) = 0 := by
  simp only [sl2Lower, lowestHolomorphicVec, discreteLiftLM_weightBasis, sub_self, Int.cast_zero,
    zero_smul, dite_eq_ite, ite_self]

/-- Highest-weight antiholomorphic annihilation $R_+(v_{-2k}) = 0$. -/
@[simp]
theorem sl2Raise_highestAntiholomorphicVec (k : ℕ) :
    sl2Raise k (highestAntiholomorphicVec k) = 0 := by
  simp only [sl2Raise, highestAntiholomorphicVec, discreteLiftLM_weightBasis, neg_add_cancel,
    Int.cast_zero, zero_smul, dite_eq_ite, ite_self]

/-- Lie bracket $[H, R_+] = 2 R_+$ on `DiscreteSeriesHC k`. -/
theorem commutator_sl2H_sl2Raise (k : ℕ) :
    (sl2H k).comp (sl2Raise k) - (sl2Raise k).comp (sl2H k) = (2 : ℂ) • sl2Raise k := by
  apply discreteSeriesHC_hom_ext
  intro idx
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, sl2H, sl2Raise,
    discreteLiftLM_weightBasis, LinearMap.map_smul]
  split_ifs with h
  · simp only [LinearMap.map_smul, discreteLiftLM_weightBasis, smul_smul, ← sub_smul, Int.cast_add,
      Int.cast_one]
    congr 1
    ring
  · simp

/-- Lie bracket $[H, R_-] = -2 R_-$ on `DiscreteSeriesHC k`. -/
theorem commutator_sl2H_sl2Lower (k : ℕ) :
    (sl2H k).comp (sl2Lower k) - (sl2Lower k).comp (sl2H k) = (-2 : ℂ) • sl2Lower k := by
  apply discreteSeriesHC_hom_ext
  intro idx
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, sl2H, sl2Lower,
    discreteLiftLM_weightBasis, LinearMap.map_smul]
  split_ifs with h
  · simp only [LinearMap.map_smul, discreteLiftLM_weightBasis, smul_smul, ← sub_smul, Int.cast_sub,
      Int.cast_one]
    congr 1
    ring
  · simp

private lemma raise_lower_weightBasis {k : ℕ} (hk : 1 ≤ k) (idx : DiscreteWeightIdx k) :
    sl2Raise k (sl2Lower k (weightBasis k idx)) =
      ((((k : ℤ) - idx.val) * (idx.val - 1 + (k : ℤ)) : ℤ) : ℂ) • weightBasis k idx := by
  rcases idx with ⟨m, hm⟩
  by_cases hmk : m = (k : ℤ)
  · subst hmk
    have hnot : ¬ k ≤ ((k : ℤ) - 1).natAbs := by omega
    simp [sl2Lower, hnot]
  · have hm1 : k ≤ (m - 1).natAbs := by omega
    have hm1p : k ≤ (m - 1 + 1).natAbs := by simpa using hm
    have hback : (⟨m - 1 + 1, hm1p⟩ : DiscreteWeightIdx k) = ⟨m, hm⟩ := Subtype.ext (by ring)
    simp only [sl2Lower, discreteLiftLM_weightBasis, hm1, ↓reduceDIte, LinearMap.map_smul,
      sl2Raise, hm1p, hback, smul_smul]
    push_cast
    rfl

private lemma lower_raise_weightBasis {k : ℕ} (hk : 1 ≤ k) (idx : DiscreteWeightIdx k) :
    sl2Lower k (sl2Raise k (weightBasis k idx)) =
      (((idx.val + (k : ℤ)) * ((k : ℤ) - (idx.val + 1)) : ℤ) : ℂ) • weightBasis k idx := by
  rcases idx with ⟨m, hm⟩
  by_cases hmk : m = -(k : ℤ)
  · subst hmk
    have hnot : ¬ k ≤ (-(k : ℤ) + 1).natAbs := by omega
    simp [sl2Raise, hnot]
  · have hp1 : k ≤ (m + 1).natAbs := by omega
    have hp1m : k ≤ (m + 1 - 1).natAbs := by simpa using hm
    have hback : (⟨m + 1 - 1, hp1m⟩ : DiscreteWeightIdx k) = ⟨m, hm⟩ := Subtype.ext (by ring)
    simp only [sl2Raise, discreteLiftLM_weightBasis, hp1, ↓reduceDIte, LinearMap.map_smul,
      sl2Lower, hp1m, hback, smul_smul]
    push_cast
    rfl

/-- Lie bracket $[R_+, R_-] = H$ on `DiscreteSeriesHC k` ($k \ge 1$). -/
theorem commutator_sl2Raise_sl2Lower {k : ℕ} (hk : 1 ≤ k) :
    (sl2Raise k).comp (sl2Lower k) - (sl2Lower k).comp (sl2Raise k) = sl2H k := by
  apply discreteSeriesHC_hom_ext
  intro idx
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, raise_lower_weightBasis hk,
    lower_raise_weightBasis hk, sl2H, discreteLiftLM_weightBasis, ← sub_smul]
  congr 1
  push_cast
  ring

/-- Constant Casimir eigenvalue $\Omega(v) = 4k(k - 1)\,v$ on `DiscreteSeriesHC k` ($k \ge 1$). -/
theorem sl2Casimir_apply {k : ℕ} (hk : 1 ≤ k) (v : DiscreteSeriesHC k) :
    sl2Casimir k v = (4 * (k : ℂ) * ((k : ℂ) - 1)) • v := by
  have heq : sl2Casimir k = (4 * (k : ℂ) * ((k : ℂ) - 1)) • LinearMap.id := by
    apply discreteSeriesHC_hom_ext
    intro idx
    simp only [sl2Casimir, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      raise_lower_weightBasis hk, lower_raise_weightBasis hk, sl2H, discreteLiftLM_weightBasis,
      LinearMap.map_smul, smul_smul, ← add_smul, LinearMap.id_apply]
    congr 1
    push_cast
    ring
  exact congrArg (fun L => L v) heq

/-- Weyl intertwining $w_0 \circ H = -H \circ w_0$ and $w_0 \circ R_+ = R_- \circ w_0$. -/
theorem weylReflect_intertwines_sl2 (k : ℕ) :
    (weylReflect k).comp (sl2H k) = -(sl2H k).comp (weylReflect k) ∧
      (weylReflect k).comp (sl2Raise k) = (sl2Lower k).comp (weylReflect k) := by
  constructor
  · apply discreteSeriesHC_hom_ext
    intro idx
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, sl2H, weylReflect,
      discreteLiftLM_weightBasis, LinearMap.map_smul, smul_smul, Int.cast_neg, ← neg_smul]
    congr 1
    ring
  · apply discreteSeriesHC_hom_ext
    intro idx
    simp only [LinearMap.comp_apply, sl2Raise, sl2Lower, weylReflect, discreteLiftLM_weightBasis,
      LinearMap.map_smul]
    have hneg_abs : (-idx.val - 1).natAbs = (idx.val + 1).natAbs := by
      rw [show -idx.val - 1 = -(idx.val + 1) by ring, Int.natAbs_neg]
    by_cases h : k ≤ (idx.val + 1).natAbs
    · have h' : k ≤ (-idx.val - 1).natAbs := hneg_abs.symm ▸ h
      have h'' : k ≤ (-(idx.val + 1)).natAbs := (Int.natAbs_neg (idx.val + 1)).symm ▸ h
      simp only [h, h', ↓reduceDIte, LinearMap.map_smul, discreteLiftLM_weightBasis, smul_smul]
      have hidx : (⟨-(idx.val + 1), h''⟩ : DiscreteWeightIdx k) = ⟨-idx.val - 1, h'⟩ :=
        Subtype.ext (by ring)
      rw [hidx]
      congr 1
      push_cast
      ring
    · have h' : ¬ k ≤ (-idx.val - 1).natAbs := hneg_abs.symm ▸ h
      simp [h, h']

/-- Weyl reflection swaps the lowest holomorphic and highest antiholomorphic vectors up to
$(-1)^k$. -/
theorem weylReflect_lowestHolomorphicVec (k : ℕ) :
    weylReflect k (lowestHolomorphicVec k) = ((-1 : ℂ) ^ k) • highestAntiholomorphicVec k := by
  simp [weylReflect, lowestHolomorphicVec, highestAntiholomorphicVec]

/-- Explicit Casimir action on the lowest-weight holomorphic vector $v_{2k}$ ($k \ge 1$). -/
theorem sl2Casimir_lowestHolomorphicVec {k : ℕ} (hk : 1 ≤ k) :
    sl2Casimir k (lowestHolomorphicVec k) =
      (4 * (k : ℂ) * ((k : ℂ) - 1)) • lowestHolomorphicVec k :=
  sl2Casimir_apply hk (lowestHolomorphicVec k)

/-! ### 2. Toric Hom-space dichotomy on the split discrete series `𝒟_{2k}` -/

/-- Space $\mathrm{Hom}_{\mathbb{C}^\times}(\mathcal{D}_{2k}, \chi_m)$ of $\mathbb{C}$-linear
functionals $\ell : \mathrm{DiscreteSeriesHC}(k) \to \mathbb{C}$ satisfying
$\ell(t \cdot v) = (t / \bar{t})^m \ell(v)$ for all $t \in \mathrm{CartanTorus}$. -/
def SplitDiscreteToricHom (k : ℕ) (m : ℤ) : Submodule ℂ (DiscreteSeriesHC k →ₗ[ℂ] ℂ) where
  carrier := {ℓ | ∀ (t : CartanTorus) (v : DiscreteSeriesHC k),
    ℓ (t • v) = torusPhase t.val m * ℓ v}
  add_mem' {ℓ₁ ℓ₂} h₁ h₂ t v := by simp only [LinearMap.add_apply, h₁ t v, h₂ t v, mul_add]
  zero_mem' _ _ := by simp
  smul_mem' _ {_} h t v := by
    simp only [LinearMap.smul_apply, smul_eq_mul, h t v]
    ring

/-- Membership criterion for `SplitDiscreteToricHom k m`. -/
theorem mem_splitDiscreteToricHom_iff {k : ℕ} {m : ℤ} {ℓ : DiscreteSeriesHC k →ₗ[ℂ] ℂ} :
    ℓ ∈ SplitDiscreteToricHom k m ↔
      ∀ (t : CartanTorus) (v : DiscreteSeriesHC k), ℓ (t • v) = torusPhase t.val m * ℓ v :=
  Iff.rfl

/-- Every $\ell \in \mathrm{SplitDiscreteToricHom}(k, m)$ vanishes on $v_{2n}$ for $n \neq m$. -/
theorem splitDiscreteToricHom_apply_weightBasis_eq_zero {k : ℕ} {m : ℤ}
    {ℓ : DiscreteSeriesHC k →ₗ[ℂ] ℂ} (hℓ : ℓ ∈ SplitDiscreteToricHom k m)
    (idx : DiscreteWeightIdx k) (hidx : idx.val ≠ m) :
    ℓ (weightBasis k idx) = 0 := by
  have heq := hℓ ⟨pythagoreanUnit⟩ (weightBasis k idx)
  rw [cartanTorus_smul_weightBasis, LinearMap.map_smul, smul_eq_mul] at heq
  have hsub : (torusPhase pythagoreanUnit idx.val - torusPhase pythagoreanUnit m) *
      ℓ (weightBasis k idx) = 0 := by linear_combination heq
  rcases mul_eq_zero.mp hsub with hphase | hval
  · exact absurd (torusPhase_pythagoreanUnit_inj (sub_eq_zero.mp hphase)) hidx
  · exact hval

/-- When $|m| < k$, `SplitDiscreteToricHom k m` is zero (`Subsingleton`). -/
theorem subsingleton_splitDiscreteToricHom_of_lt {k : ℕ} {m : ℤ} (hm : m.natAbs < k) :
    Subsingleton (SplitDiscreteToricHom k m) := by
  refine ⟨fun ℓ₁ ℓ₂ => Subtype.ext ?_⟩
  apply discreteSeriesHC_hom_ext
  intro idx
  have hne : idx.val ≠ m := by
    have hge := idx.prop
    omega
  rw [splitDiscreteToricHom_apply_weightBasis_eq_zero ℓ₁.2 idx hne,
    splitDiscreteToricHom_apply_weightBasis_eq_zero ℓ₂.2 idx hne]

/-- When $|m| < k$, $\dim_{\mathbb{C}} \mathrm{SplitDiscreteToricHom}(k, m) = 0$. -/
theorem finrank_splitDiscreteToricHom_of_lt {k : ℕ} {m : ℤ} (hm : m.natAbs < k) :
    Module.finrank ℂ (SplitDiscreteToricHom k m) = 0 := by
  have _ := subsingleton_splitDiscreteToricHom_of_lt hm
  exact Module.finrank_zero_of_subsingleton

/-- Canonical coordinate toric linear form in `SplitDiscreteToricHom k m` when $k \le |m|$. -/
def splitDiscreteToricFunctional (k : ℕ) (m : ℤ) (hm : k ≤ m.natAbs) :
    SplitDiscreteToricHom k m :=
  ⟨discreteCoordLM k ⟨m, hm⟩, by
    let idx0 : DiscreteWeightIdx k := ⟨m, hm⟩
    intro t v
    rw [discreteSeriesHC_torus_smul_def]
    have heq : (discreteCoordLM k idx0).comp (discreteTorusLM k t.val) =
        torusPhase t.val m • discreteCoordLM k idx0 := by
      apply discreteSeriesHC_hom_ext
      intro idx
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul, discreteTorusLM,
        discreteLiftLM_weightBasis, LinearMap.map_smul, discreteCoordLM_weightBasis]
      by_cases h : idx = idx0
      · subst h
        simp [idx0]
      · simp [h]
    exact congrArg (fun L => L v) heq⟩

/-- Evaluation map $\ell \mapsto \ell(v_{2m})$ on `SplitDiscreteToricHom k m`. -/
def splitDiscreteEvalLM (k : ℕ) (m : ℤ) (hm : k ≤ m.natAbs) :
    SplitDiscreteToricHom k m →ₗ[ℂ] ℂ where
  toFun ℓ := ℓ.1 (weightBasis k ⟨m, hm⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Explicit linear equivalence `SplitDiscreteToricHom k m ≃ₗ[ℂ] ℂ` when $k \le |m|$. -/
def splitDiscreteToricHomEquiv (k : ℕ) (m : ℤ) (hm : k ≤ m.natAbs) :
    SplitDiscreteToricHom k m ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofBijective (splitDiscreteEvalLM k m hm)
    ⟨by
      let idx0 : DiscreteWeightIdx k := ⟨m, hm⟩
      intro ℓ₁ ℓ₂ h
      change ℓ₁.1 (weightBasis k idx0) = ℓ₂.1 (weightBasis k idx0) at h
      apply Subtype.ext
      apply discreteSeriesHC_hom_ext
      intro idx
      by_cases hidx : idx = idx0
      · subst hidx
        exact h
      · have hne : idx.val ≠ m := fun hv => hidx (Subtype.ext hv)
        rw [splitDiscreteToricHom_apply_weightBasis_eq_zero ℓ₁.2 idx hne,
          splitDiscreteToricHom_apply_weightBasis_eq_zero ℓ₂.2 idx hne],
    by
      intro c
      refine ⟨c • splitDiscreteToricFunctional k m hm, ?_⟩
      change c * discreteCoordLM k ⟨m, hm⟩ (weightBasis k ⟨m, hm⟩) = c
      simp⟩

/-- When $k \le |m|$, $\dim_{\mathbb{C}} \mathrm{SplitDiscreteToricHom}(k, m) = 1$. -/
theorem finrank_splitDiscreteToricHom_of_le {k : ℕ} {m : ℤ} (hm : k ≤ m.natAbs) :
    Module.finrank ℂ (SplitDiscreteToricHom k m) = 1 := by
  rw [LinearEquiv.finrank_eq (splitDiscreteToricHomEquiv k m hm), Module.finrank_self]

/-! ### 3. Unified Archimedean Saito-Tunnell dichotomy, witnesses, and odd-character sharpness -/

/-- **Unified Archimedean Saito-Tunnell Multiplicity-One Formula**: for every modular weight
$2k$ ($k \ge 1$) and every torus character $\chi_m(z) = (z / \bar{z})^m$ ($m \in \mathbb{Z}$),
the sum of toric Hom-dimensions across $\mathbb{H}[\mathbb{R}]^\times$ and
$\mathrm{PGL}_2(\mathbb{R})$ equals $1$. -/
theorem finrank_quatToricHom_add_splitDiscreteToricHom {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    Module.finrank ℂ (QuatToricHom k m) + Module.finrank ℂ (SplitDiscreteToricHom k m) = 1 := by
  by_cases hm : m.natAbs < k
  · rw [finrank_quatToricHom_of_lt hk hm, finrank_splitDiscreteToricHom_of_lt hm]
  · have hle : k ≤ m.natAbs := not_lt.mp hm
    rw [finrank_quatToricHom_of_le hk hle, finrank_splitDiscreteToricHom_of_le hle]

/-- **Archimedean Weight Dichotomy**: for $k \ge 1$ and $m \in \mathbb{Z}$, $|m| < k$ selects
the definite quaternion algebra $\mathbb{H}[\mathbb{R}]^\times$, whereas $|m| \ge k$ selects the
split discrete series $\mathcal{D}_{2k}$. -/
theorem archimedean_saito_tunnell_dichotomy {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    (m.natAbs < k ∧ Module.finrank ℂ (QuatToricHom k m) = 1 ∧
        Module.finrank ℂ (SplitDiscreteToricHom k m) = 0) ∨
      (k ≤ m.natAbs ∧ Module.finrank ℂ (QuatToricHom k m) = 0 ∧
        Module.finrank ℂ (SplitDiscreteToricHom k m) = 1) := by
  by_cases hm : m.natAbs < k
  · exact Or.inl ⟨hm, finrank_quatToricHom_of_lt hk hm, finrank_splitDiscreteToricHom_of_lt hm⟩
  · have hle : k ≤ m.natAbs := not_lt.mp hm
    exact Or.inr ⟨hle, finrank_quatToricHom_of_le hk hle, finrank_splitDiscreteToricHom_of_le hle⟩

/-- Exclusive-or nontriviality of the quaternionic and split Archimedean toric Hom-spaces. -/
theorem archimedean_toric_xor {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    Xor (Nontrivial (QuatToricHom k m)) (Nontrivial (SplitDiscreteToricHom k m)) := by
  by_cases hm : m.natAbs < k
  · have hnt : Nontrivial (QuatToricHom k m) := by
      refine ⟨⟨0, quatToricFunctional k m hk hm, fun h0 => ?_⟩⟩
      let j0 : Fin (2 * k - 2 + 1) := ⟨(m + ((k : ℤ) - 1)).toNat, by omega⟩
      have heval : quatToricEvalLM k m j0 0 =
          quatToricEvalLM k m j0 (quatToricFunctional k m hk hm) := congrArg _ h0
      change (0 : ℂ) = (homogBasis (2 * k - 2) j0).coeff j0 at heval
      simp [homogBasis_coeff] at heval
    have _ := subsingleton_splitDiscreteToricHom_of_lt hm
    exact Or.inl ⟨hnt, not_nontrivial _⟩
  · have hle : k ≤ m.natAbs := not_lt.mp hm
    have hnt : Nontrivial (SplitDiscreteToricHom k m) := by
      refine ⟨⟨0, splitDiscreteToricFunctional k m hle, fun h0 => ?_⟩⟩
      have heval : splitDiscreteEvalLM k m hle 0 =
          splitDiscreteEvalLM k m hle (splitDiscreteToricFunctional k m hle) := congrArg _ h0
      change (0 : ℂ) = discreteCoordLM k ⟨m, hle⟩ (weightBasis k ⟨m, hle⟩) at heval
      simp at heval
    have _ := subsingleton_quatToricHom_of_le hk hle
    exact Or.inr ⟨hnt, not_nontrivial _⟩

/-- Elliptic-curve / weight-$2$ newform Heegner regime $(k, m) = (1, 0)$:
$\mathbb{H}[\mathbb{R}]^\times$ carries the unique toric period with unit norm ratio. -/
theorem heegner_weight_two_witness :
    Module.finrank ℂ (HomogPoly2 (2 * 1 - 2)) = 1 ∧
      Module.finrank ℂ (QuatToricHom 1 0) = 1 ∧
      Module.finrank ℂ (SplitDiscreteToricHom 1 0) = 0 ∧
      toricNormRatio 1 = 1 :=
  ⟨finrank_homogPoly2_even (by decide),
    finrank_quatToricHom_of_lt (by decide) (by decide),
    finrank_splitDiscreteToricHom_of_lt (by decide),
    toricNormRatio_one⟩

/-- Split real discrete-series regime $(k, m) = (1, 1)$: $\mathcal{D}_2$ carries the unique
toric period while the quaternionic period space vanishes. -/
theorem split_weight_two_witness :
    Module.finrank ℂ (QuatToricHom 1 1) = 0 ∧
      Module.finrank ℂ (SplitDiscreteToricHom 1 1) = 1 :=
  ⟨finrank_quatToricHom_of_le (by decide) (by decide),
    finrank_splitDiscreteToricHom_of_le (by decide)⟩

/-- Weight-$4$ quaternionic regime $(k, m) = (2, 1)$ ($|m| = 1 < 2 = k$):
$\dim_{\mathbb{C}} \mathrm{HomogPoly2}(2) = 3$, the quaternionic toric Hom-space is $1$-dimensional,
the split discrete series toric Hom-space vanishes, and the central norm ratio equals $2$. -/
theorem quaternionic_weight_four_witness :
    Module.finrank ℂ (HomogPoly2 (2 * 2 - 2)) = 3 ∧
      Module.finrank ℂ (QuatToricHom 2 1) = 1 ∧
      Module.finrank ℂ (SplitDiscreteToricHom 2 1) = 0 ∧
      toricNormRatio 2 = 2 :=
  ⟨finrank_homogPoly2_even (by decide),
    finrank_quatToricHom_of_lt (by decide) (by decide),
    finrank_splitDiscreteToricHom_of_lt (by decide),
    toricNormRatio_two⟩

/-- General unit-circle Hom-space on `HomogPoly2 (2 * k - 2)` against $(z / \|z\|)^r$. -/
def QuatGenToricHom (k : ℕ) (r : ℤ) : Submodule ℂ (HomogPoly2 (2 * k - 2) →ₗ[ℂ] ℂ) where
  carrier := {ℓ | ∀ (z : ℂˣ) (P : HomogPoly2 (2 * k - 2)),
    ℓ (complexQuatUnit z • P) = unitPhase z ^ r * ℓ P}
  add_mem' {ℓ₁ ℓ₂} h₁ h₂ z P := by simp only [LinearMap.add_apply, h₁ z P, h₂ z P, mul_add]
  zero_mem' _ _ := by simp
  smul_mem' _ {_} h z P := by
    simp only [LinearMap.smul_apply, smul_eq_mul, h z P]
    ring

/-- General unit-circle Hom-space on `DiscreteSeriesHC k` against $(t / \|t\|)^r$. -/
def SplitDiscreteGenToricHom (k : ℕ) (r : ℤ) : Submodule ℂ (DiscreteSeriesHC k →ₗ[ℂ] ℂ) where
  carrier := {ℓ | ∀ (t : CartanTorus) (v : DiscreteSeriesHC k),
    ℓ (t • v) = unitPhase t.val ^ r * ℓ v}
  add_mem' {ℓ₁ ℓ₂} h₁ h₂ t v := by simp only [LinearMap.add_apply, h₁ t v, h₂ t v, mul_add]
  zero_mem' _ _ := by simp
  smul_mem' _ {_} h t v := by
    simp only [LinearMap.smul_apply, smul_eq_mul, h t v]
    ring

/-- At even exponents $r = 2m$, the general unit-circle Hom-spaces coincide with `QuatToricHom`
and `SplitDiscreteToricHom`. -/
theorem genToricHom_two_mul_eq (k : ℕ) (m : ℤ) :
    QuatGenToricHom k (2 * m) = QuatToricHom k m ∧
      SplitDiscreteGenToricHom k (2 * m) = SplitDiscreteToricHom k m := by
  refine ⟨?_, ?_⟩
  · ext ℓ
    exact forall₂_congr (fun z _ => by rw [unitPhase_zpow_two_mul])
  · ext ℓ
    exact forall₂_congr (fun t _ => by rw [unitPhase_zpow_two_mul])

/-- **Central-Character Sharpness Counterexample**: for every odd exponent $r = 2m + 1$
(nontrivial at $-1 \in \mathbb{R}^\times$) and every $k \ge 1$, both `QuatGenToricHom` and
`SplitDiscreteGenToricHom` vanish simultaneously (`finrank = 0` on both sides). -/
theorem odd_character_obstruction_both_vanish {k : ℕ} (hk : 1 ≤ k) (m : ℤ) :
    Subsingleton (QuatGenToricHom k (2 * m + 1)) ∧
      Subsingleton (SplitDiscreteGenToricHom k (2 * m + 1)) ∧
      Module.finrank ℂ (QuatGenToricHom k (2 * m + 1)) = 0 ∧
      Module.finrank ℂ (SplitDiscreteGenToricHom k (2 * m + 1)) = 0 := by
  have hneg : realToComplexUnit (-1 : ℝˣ) = (-1 : ℂˣ) := realToComplexUnit_neg_one
  have hsubQ : Subsingleton (QuatGenToricHom k (2 * m + 1)) := ⟨fun ℓ₁ ℓ₂ => by
    ext P
    have hval : ∀ ℓ : QuatGenToricHom k (2 * m + 1), ℓ.1 P = 0 := fun ℓ => by
      have heq := ℓ.2 (-1 : ℂˣ) P
      rw [← hneg, complexQuatUnit_realToComplexUnit, realQuatUnit_smul hk, hneg,
        unitPhase_neg_one_odd] at heq
      linear_combination (1 / 2 : ℂ) * heq
    rw [hval ℓ₁, hval ℓ₂]⟩
  have hsubD : Subsingleton (SplitDiscreteGenToricHom k (2 * m + 1)) := ⟨fun ℓ₁ ℓ₂ => by
    ext v
    have hval : ∀ ℓ : SplitDiscreteGenToricHom k (2 * m + 1), ℓ.1 v = 0 := fun ℓ => by
      have heq := ℓ.2 ⟨-1⟩ v
      have ht : (⟨(-1 : ℂˣ)⟩ : CartanTorus) = ⟨realToComplexUnit (-1 : ℝˣ)⟩ := by rw [hneg]
      rw [ht, realToComplexUnit_smul_discreteSeriesHC] at heq
      change ℓ.1 v = unitPhase (realToComplexUnit (-1 : ℝˣ)) ^ (2 * m + 1) * ℓ.1 v at heq
      rw [hneg, unitPhase_neg_one_odd] at heq
      linear_combination (1 / 2 : ℂ) * heq
    rw [hval ℓ₁, hval ℓ₂]⟩
  exact ⟨hsubQ, hsubD, Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton⟩

/-- Concrete lowest holomorphic weight-`2` vector in `DiscreteSeriesHC 1`. -/
def weightTwoLowestVec : DiscreteSeriesHC 1 := lowestHolomorphicVec 1

/-- Concrete highest antiholomorphic weight-`-2` vector in `DiscreteSeriesHC 1`. -/
def weightTwoHighestAntiVec : DiscreteSeriesHC 1 := highestAntiholomorphicVec 1

end Automorphic.ArchimedeanToric
