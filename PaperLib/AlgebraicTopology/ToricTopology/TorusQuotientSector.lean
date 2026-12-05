module

public import PaperLib.AlgebraicTopology.ToricTopology.Quasitoric
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.Algebra.GroupWithZero

import Mathlib.Data.Int.GCD
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Complexity-One Linear Torus Quotients and Corner Sectors

For $(S^1)^n \curvearrowright \mathbb{C}^n$ and weights $c : \mathrm{Fin}\,n \to \mathbb{Z}$, the
codimension-one relation subgroup $T_c = \{t \in (S^1)^n \mid \prod_i t_i^{c_i} = 1\}$ models
linear complexity-one torus actions. We establish: (1) orthant boundary flattening
$\partial \mathbb{R}_{\ge 0}^m \cong H_m \cong \mathbb{R}^{m - 1}$ and half-space splitting
$\mathbb{R}_{\ge 0}^k \cong \mathbb{R}^{k - 1} \times \mathbb{R}_{\ge 0}$; (2) primitivity,
path-connectedness, weight-matrix realization of $T_c$, and general-position criteria; (3) the
general-position quotient $\mathbb{C}^m / T_c \cong H_m \times \mathbb{C} \cong \mathbb{R}^{m + 1}$
requiring only $0 < m$ and $\forall i,\, c_i \neq 0$; (4) the split corner-sector homeomorphism
$\mathbb{C}^n / T_c \cong \mathbb{R}^{m + 1} \times \mathbb{R}_{\ge 0}^{n - m}$ (and half-space
form $\mathbb{R}^n \times \mathbb{R}_{\ge 0}$ for $0 < m < n$, plus $c = 0$); (5) positive,
boundary-sector, non-primitive, and disconnectedness sharpness witnesses.

## Main declarations

`OrthantBoundary`, `ZeroSumSpace`, `finMin`, `finAvg`, `orthantBoundaryHomeoZeroSum`,
`zeroSumSpaceHomeoFinSucc`, `zeroSumSpaceHomeoFin`, `orthantBoundaryHomeoFin`,
`nnrealPowHomeoBoundaryProd`, `nnrealPowHomeoHalfSpace`, `relationChar`, `relationSubtorus`,
`IsPrimitiveWeights`, `isPrimitiveWeights_iff_gcd_eq_one`, `relationCharSection`,
`isPrimitiveWeights_iff_forall_prime_not_dvd`, `exists_real_lift_sum_zero`,
`pathConnectedSpace_relationSubtorus`, `weightLinearMap`, `relationKernel`,
`range_weightLinearMap_circleTorusHom_eq`, `IsGeneralPositionWeights`, `unitPhase`,
`generalPositionMap`, `isProperMap_generalPositionMap`, `quotientHomeoOfClosedMap`,
`quotientHomeoOfSection`, `quotientRelationSubtorusHomeo`, `quotientRelationSubtorusHomeoFin`,
`quotientRelationSubtorusHomeoEuclidean`, `complexOrbitCircleHomeoNNReal`,
`piComplexOrbitFullTorusHomeo`, `supportCard`, `cornerDepth`, `quotientRelationSubtorusSplitHomeo`,
`quotientRelationSubtorusCornerHomeo`, `quotientRelationSubtorusHalfSpaceHomeo`,
`quotientRelationSubtorusZeroHomeo`, `quotientRelationSubtorusZeroHalfSpaceHomeo`,
`quotientRelationSubtorusOneNegOneHomeo`, `quotientRelationSubtorusOneNegOneZeroHomeo`,
`not_isConnected_relationSubtorus_two_two`.
-/

@[expose] public section

namespace TopologicalSpace

/-! ### 1. Standard orthant, boundary flattening, and zero-sum hyperplane -/
section OrthantFlattening
/-- Boundary $\partial \mathbb{R}_{\ge 0}^m = \{s \mid \exists i,\, s_i = 0\}$ of the orthant. -/
abbrev OrthantBoundary (m : ℕ) : Type := {s : Fin m → NNReal // ∃ i, s i = 0}

/-- Zero-sum hyperplane $H_m = \{v \in \mathbb{R}^m \mid \sum_{i = 0}^{m - 1} v_i = 0\}$. -/
abbrev ZeroSumSpace (m : ℕ) : Type := {v : Fin m → ℝ // ∑ i, v i = 0}

/-- Minimum coordinate $\min_i f(i)$ of `f : Fin m → α` for a linear order `α` when `0 < m`. -/
def finMin {m : ℕ} {α : Type*} [LinearOrder α] (hm : 0 < m) (f : Fin m → α) : α :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) f

lemma finMin_def {m : ℕ} {α : Type*} [LinearOrder α] (hm : 0 < m) (f : Fin m → α) :
    finMin hm f = Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) f := rfl

lemma finMin_le {m : ℕ} {α : Type*} [LinearOrder α] (hm : 0 < m) (f : Fin m → α) (i : Fin m) :
    finMin hm f ≤ f i := Finset.inf'_le f (Finset.mem_univ i)

@[grind =] lemma le_finMin_iff {m : ℕ} {α : Type*} [LinearOrder α] (hm : 0 < m)
    {f : Fin m → α} {a : α} : a ≤ finMin hm f ↔ ∀ i : Fin m, a ≤ f i := by
  rw [finMin_def, Finset.le_inf'_iff]; simp

/-- `finMin hm f` is attained at some coordinate `i : Fin m`. -/
theorem exists_finMin_eq {m : ℕ} {α : Type*} [LinearOrder α] (hm : 0 < m) (f : Fin m → α) :
    ∃ i : Fin m, f i = finMin hm f :=
  let ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) f
  ⟨i, hi.symm⟩

/-- Adding a constant shifts `finMin` by that constant in any ordered additive type. -/
@[simp] theorem finMin_add_const {m : ℕ} {α : Type*} [Add α] [LinearOrder α] [AddRightMono α]
    (hm : 0 < m) (f : Fin m → α) (a : α) : finMin hm (fun i ↦ f i + a) = finMin hm f + a :=
  le_antisymm (let ⟨i, hi⟩ := exists_finMin_eq hm f; (finMin_le hm _ i).trans (by rw [hi]))
    ((le_finMin_iff hm).mpr fun i ↦ add_le_add_left (finMin_le hm f i) a)

/-- Subtracting a constant shifts `finMin` on `ℝ` by that constant. -/
@[simp] theorem finMin_sub_const_real {m : ℕ} (hm : 0 < m) (f : Fin m → ℝ) (a : ℝ) :
    finMin hm (fun i ↦ f i - a) = finMin hm f - a := by simp [sub_eq_add_neg]

/-- If `f` is bounded below by `a` and attains `a`, then `finMin hm f = a`. -/
theorem finMin_eq_of_le_of_exists {m : ℕ} {α : Type*} [LinearOrder α] (hm : 0 < m)
    {f : Fin m → α} {a : α} (hle : ∀ i, a ≤ f i) (heq : ∃ i, f i = a) : finMin hm f = a :=
  let ⟨i, hi⟩ := heq; le_antisymm ((finMin_le hm f i).trans hi.le) ((le_finMin_iff hm).mpr hle)

private lemma continuous_finset_inf'_aux {ι α : Type*} [LinearOrder α] [TopologicalSpace α]
    [ContinuousInf α] (s : Finset ι) (hs : s.Nonempty) :
    Continuous (fun f : ι → α ↦ s.inf' hs f) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using continuous_apply a
  | cons a t ha ht ih => simpa only [Finset.inf'_cons ht] using (continuous_apply a).inf ih

/-- `finMin hm` is continuous on `Fin m → α` for any linearly ordered space with continuous inf. -/
@[fun_prop] theorem continuous_finMin {m : ℕ} {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [ContinuousInf α] (hm : 0 < m) : Continuous (finMin (α := α) hm) :=
  continuous_finset_inf'_aux Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)

/-- Coordinatewise average $\frac{1}{m} \sum_{j = 0}^{m - 1} f(j)$ of `f : Fin m → ℝ`. -/
noncomputable def finAvg {m : ℕ} (f : Fin m → ℝ) : ℝ := (∑ j : Fin m, f j) / (m : ℝ)

lemma finAvg_def {m : ℕ} (f : Fin m → ℝ) : finAvg f = (∑ j : Fin m, f j) / (m : ℝ) := rfl

/-- Subtracting `finAvg f` from each coordinate yields a zero-sum vector when `0 < m`. -/
theorem sum_sub_finAvg {m : ℕ} (hm : 0 < m) (f : Fin m → ℝ) :
    ∑ i : Fin m, (f i - finAvg f) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    finAvg_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne'), sub_self]

/-- `finAvg` is continuous on `Fin m → ℝ`. -/
@[fun_prop] theorem continuous_finAvg {m : ℕ} : Continuous (finAvg (m := m)) := by
  unfold finAvg; fun_prop

/-- Piecewise-linear homeomorphism flattening `OrthantBoundary m` onto `ZeroSumSpace m`. -/
noncomputable def orthantBoundaryHomeoZeroSum {m : ℕ} (hm : 0 < m) :
    OrthantBoundary m ≃ₜ ZeroSumSpace m where
  toFun s := ⟨fun i ↦ (s.1 i : ℝ) - finAvg (fun j ↦ (s.1 j : ℝ)), sum_sub_finAvg hm _⟩
  invFun v := ⟨fun i ↦ ⟨v.1 i - finMin hm v.1, sub_nonneg.mpr (finMin_le hm v.1 i)⟩,
    let ⟨i, hi⟩ := exists_finMin_eq hm v.1; ⟨i, Subtype.ext (by simp [hi])⟩⟩
  left_inv s := Subtype.ext (funext fun i ↦ Subtype.ext (by
    have hmin0 : finMin hm (fun j ↦ (s.1 j : ℝ)) = 0 := finMin_eq_of_le_of_exists hm
      (fun j ↦ (s.1 j).coe_nonneg) (let ⟨j, hj⟩ := s.2; ⟨j, by simp [hj]⟩)
    change (s.1 i : ℝ) - finAvg _ - finMin hm (fun j ↦ (s.1 j : ℝ) - finAvg _) = (s.1 i : ℝ)
    rw [finMin_sub_const_real, hmin0]; ring))
  right_inv v := Subtype.ext (funext fun i ↦ by
    have havg : finAvg (fun j ↦ v.1 j - finMin hm v.1) = -finMin hm v.1 := by
      rw [finAvg_def, Finset.sum_sub_distrib, v.2, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, zero_sub, neg_div,
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hm.ne')]
    change (v.1 i - finMin hm v.1) - finAvg (fun j ↦ v.1 j - finMin hm v.1) = v.1 i
    rw [havg]; ring)
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun i ↦
    (NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_subtype_val)).sub
      (continuous_finAvg.comp (continuous_pi fun j ↦
        NNReal.continuous_coe.comp ((continuous_apply j).comp continuous_subtype_val)))) _
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun i ↦ Continuous.subtype_mk
    (((continuous_apply i).comp continuous_subtype_val).sub
      ((continuous_finMin hm).comp continuous_subtype_val)) _) _

@[simp] lemma orthantBoundaryHomeoZeroSum_apply {m : ℕ} (hm : 0 < m) (s : OrthantBoundary m)
    (i : Fin m) : (orthantBoundaryHomeoZeroSum hm s).1 i =
    (s.1 i : ℝ) - finAvg (fun j ↦ (s.1 j : ℝ)) := rfl

@[simp] lemma orthantBoundaryHomeoZeroSum_symm_apply {m : ℕ} (hm : 0 < m) (v : ZeroSumSpace m)
    (i : Fin m) : ((orthantBoundaryHomeoZeroSum hm).symm v).1 i =
    ⟨v.1 i - finMin hm v.1, sub_nonneg.mpr (finMin_le hm v.1 i)⟩ := rfl

/-- Linear homeomorphism identifying `ZeroSumSpace (k + 1)` with `Fin k → ℝ`. -/
def zeroSumSpaceHomeoFinSucc (k : ℕ) : ZeroSumSpace (k + 1) ≃ₜ (Fin k → ℝ) where
  toFun v i := v.1 i.castSucc
  invFun x := ⟨Fin.lastCases (-(∑ i : Fin k, x i)) x, by rw [Fin.sum_univ_castSucc]; simp⟩
  left_inv v := by
    apply Subtype.ext; ext j; refine Fin.lastCases ?_ (fun _ ↦ by simp) j
    have := v.2; rw [Fin.sum_univ_castSucc] at this; simp; linarith
  right_inv _ := funext fun _ ↦ by simp
  continuous_toFun := continuous_pi fun i ↦
    (continuous_apply i.castSucc).comp continuous_subtype_val
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun j ↦
    Fin.lastCases (by simp only [Fin.lastCases_last]; fun_prop)
      (fun i ↦ by simpa using continuous_apply i) j) _

/-- Linear homeomorphism identifying `ZeroSumSpace m` with `Fin (m - 1) → ℝ` for `0 < m`. -/
def zeroSumSpaceHomeoFin : ∀ {m : ℕ}, 0 < m → ZeroSumSpace m ≃ₜ (Fin (m - 1) → ℝ)
  | k + 1, _ => zeroSumSpaceHomeoFinSucc k

/-- Flattening homeomorphism `OrthantBoundary m ≃ₜ (Fin (m - 1) → ℝ)` for `0 < m`. -/
noncomputable def orthantBoundaryHomeoFin {m : ℕ} (hm : 0 < m) :
    OrthantBoundary m ≃ₜ (Fin (m - 1) → ℝ) :=
  (orthantBoundaryHomeoZeroSum hm).trans (zeroSumSpaceHomeoFin hm)

/-- Decomposition of `(Fin k → NNReal)` as `OrthantBoundary k × NNReal` for `0 < k`. -/
noncomputable def nnrealPowHomeoBoundaryProd {k : ℕ} (hk : 0 < k) :
    (Fin k → NNReal) ≃ₜ OrthantBoundary k × NNReal where
  toFun s := (⟨fun i ↦ s i - finMin hk s, let ⟨i, hi⟩ := exists_finMin_eq hk s
    ⟨i, by change s i - finMin hk s = 0; rw [hi, tsub_self]⟩⟩, finMin hk s)
  invFun p i := p.1.1 i + p.2
  left_inv s := funext fun i ↦ tsub_add_cancel_of_le (finMin_le hk s i)
  right_inv := fun ⟨b, r⟩ ↦ by
    have hmin : finMin hk (fun i ↦ b.1 i + r) = r := by
      rw [finMin_add_const, finMin_eq_of_le_of_exists hk (fun _ ↦ zero_le) b.2, zero_add]
    exact Prod.ext (Subtype.ext (funext fun i ↦ by simp [hmin])) hmin
  continuous_toFun := by fun_prop
  continuous_invFun := continuous_pi fun i ↦
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).add continuous_snd

/-- Half-space homeomorphism `(Fin k → NNReal) ≃ₜ (Fin (k - 1) → ℝ) × NNReal` for `0 < k`. -/
noncomputable def nnrealPowHomeoHalfSpace {k : ℕ} (hk : 0 < k) :
    (Fin k → NNReal) ≃ₜ (Fin (k - 1) → ℝ) × NNReal :=
  (nnrealPowHomeoBoundaryProd hk).trans ((orthantBoundaryHomeoFin hk).prodCongr (Homeomorph.refl _))
end OrthantFlattening

/-! ### 2. Codimension-one relation subtorus, primitivity, and weight matrices -/
section RelationCharSection
variable {ι : Type*}
/-- Splitting homomorphism `Circle →* (ι → Circle)` sending $u \mapsto (u^{b_i})_{i \in \iota}$. -/
noncomputable def relationCharSection (b : ι → ℤ) : Circle →* (ι → Circle) where
  toFun u i := u ^ (b i); map_one' := funext fun _ ↦ one_zpow _
  map_mul' u v := funext fun _ ↦ mul_zpow u v _

@[simp, grind =] lemma relationCharSection_apply (b : ι → ℤ) (u : Circle) (i : ι) :
    relationCharSection b u i = u ^ (b i) := rfl

/-- The $\mathbb{Z}$-linear map `u ↦ (i ↦ ∑ j, u j * α i j)` induced by integer weights `α`. -/
def weightLinearMap {κ : Type*} [Fintype κ] (α : ι → κ → ℤ) : (κ → ℤ) →ₗ[ℤ] (ι → ℤ) where
  toFun u i := ∑ j : κ, u j * α i j
  map_add' _ _ := funext fun _ ↦ by simp [add_mul, Finset.sum_add_distrib]
  map_smul' r u := funext fun _ ↦ by simp [Finset.mul_sum, mul_assoc]

@[simp, grind =] lemma weightLinearMap_apply {κ : Type*} [Fintype κ] (α : ι → κ → ℤ)
    (u : κ → ℤ) (i : ι) : weightLinearMap α u i = ∑ j : κ, u j * α i j := rfl

lemma weightLinearMap_classicalSingle {κ : Type*} [Fintype κ] (α : ι → κ → ℤ)
    (j : κ) (i : ι) : weightLinearMap α (Pi.classicalSingle j 1) i = α i j := by
  classical rw [weightLinearMap_apply, Finset.sum_eq_single j (fun _ _ hk ↦ by simp [hk]) (by simp)]
  simp

/-- Torus map evaluation `t ↦ (∏ j, t j ^ α i j)`. -/
theorem weightLinearMap_circleTorusHom_apply {κ : Type*} [Fintype κ] (α : ι → κ → ℤ)
    (t : κ → Circle) (i : ι) :
    (weightLinearMap α).circleTorusHom t i = ∏ j : κ, (t j) ^ (α i j) := by
  rw [LinearMap.circleTorusHom_apply]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [weightLinearMap_classicalSingle]
end RelationCharSection

section RelationSubtorus
variable {ι : Type*} [Fintype ι]
private lemma circle_exp_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    Circle.exp (∑ i ∈ s, f i) = ∏ i ∈ s, Circle.exp (f i) :=
  Finset.cons_induction (by simp)
    (fun a t ha ih ↦ by rw [Finset.sum_cons, Finset.prod_cons, Circle.exp_add, ih]) s

private lemma prod_zpow_eq_zpow_sum {α : Type*} (s : Finset α) (u : Circle) (f : α → ℤ) :
    ∏ i ∈ s, u ^ (f i) = u ^ (∑ i ∈ s, f i) :=
  Finset.cons_induction (by simp)
    (fun a t ha ih ↦ by rw [Finset.prod_cons, Finset.sum_cons, zpow_add, ih]) s

/-- Monomial character $\chi_c : (S^1)^\iota \to S^1$, $\chi_c(t) = \prod_i t_i^{c_i}$. -/
noncomputable def relationChar (c : ι → ℤ) : (ι → Circle) →* Circle where
  toFun t := ∏ i : ι, (t i) ^ (c i); map_one' := by simp
  map_mul' _ _ := by simp [mul_zpow, Finset.prod_mul_distrib]

@[simp, grind =] lemma relationChar_apply (c : ι → ℤ) (t : ι → Circle) :
    relationChar c t = ∏ i : ι, (t i) ^ (c i) := rfl

/-- `relationChar c` is continuous on `(ι → Circle)`. -/
@[fun_prop] theorem continuous_relationChar (c : ι → ℤ) : Continuous (relationChar c) :=
  continuous_finsetProd _ fun i _ ↦ (continuous_zpow _).comp (continuous_apply i)

/-- Codimension-one relation subgroup $T_c = \{t \in (S^1)^\iota \mid \prod_i t_i^{c_i} = 1\}$. -/
noncomputable def relationSubtorus (c : ι → ℤ) : Subgroup (ι → Circle) := (relationChar c).ker

lemma relationSubtorus_def (c : ι → ℤ) : relationSubtorus c = (relationChar c).ker := rfl

@[simp, grind =] theorem mem_relationSubtorus_iff {c : ι → ℤ} {t : ι → Circle} :
    t ∈ relationSubtorus c ↔ ∏ i : ι, (t i) ^ (c i) = 1 := MonoidHom.mem_ker

/-- For the zero weight vector `c = 0`, `relationSubtorus 0` is the full torus `⊤`. -/
@[simp] theorem relationSubtorus_zero : relationSubtorus (0 : ι → ℤ) = ⊤ := by ext; simp

/-- Every relation subgroup `relationSubtorus c` is closed in `(ι → Circle)`. -/
theorem isClosed_relationSubtorus (c : ι → ℤ) :
    IsClosed (relationSubtorus c : Set (ι → Circle)) :=
  isClosed_eq (continuous_relationChar c) continuous_const

/-- Every relation subgroup `relationSubtorus c` is compact in `(ι → Circle)`. -/
theorem isCompact_relationSubtorus (c : ι → ℤ) :
    IsCompact (relationSubtorus c : Set (ι → Circle)) := (isClosed_relationSubtorus c).isCompact

/-- The relation subgroup `relationSubtorus c` is a compact topological space. -/
instance instCompactSpaceRelationSubtorus (c : ι → ℤ) : CompactSpace (relationSubtorus c) :=
  isCompact_iff_compactSpace.mp (isCompact_relationSubtorus c)

/-- A weight vector `c : ι → ℤ` is primitive if $\exists b,\, \sum_i b_i c_i = 1$. -/
def IsPrimitiveWeights (c : ι → ℤ) : Prop := ∃ b : ι → ℤ, ∑ i : ι, b i * c i = 1

lemma isPrimitiveWeights_def (c : ι → ℤ) :
    IsPrimitiveWeights c = ∃ b : ι → ℤ, ∑ i : ι, b i * c i = 1 := rfl

private theorem exists_linear_comb_eq_finset_gcd {α : Type*} (s : Finset α) (c : α → ℤ) :
    ∃ b : α → ℤ, ∑ i ∈ s, b i * c i = s.gcd c := by
  classical
  refine Finset.induction_on s ⟨0, by simp⟩ fun a t ha ⟨b, hb⟩ ↦ ?_
  rw [Finset.gcd_insert]
  refine ⟨fun i ↦ if i = a then Int.gcdA (c a) (t.gcd c) else Int.gcdB (c a) (t.gcd c) * b i, ?_⟩
  rw [Finset.sum_insert ha]; simp only [ite_true]
  have hsum : ∑ i ∈ t, (if i = a then Int.gcdA (c a) (t.gcd c) else
      Int.gcdB (c a) (t.gcd c) * b i) * c i = Int.gcdB (c a) (t.gcd c) * ∑ i ∈ t, b i * c i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i hi ↦ by
      simp [ne_of_mem_of_not_mem hi ha, mul_assoc]
  rw [hsum, hb]; change _ = (Int.gcd (c a) (t.gcd c) : ℤ); rw [Int.gcd_eq_gcd_ab]; ring

/-- Primitivity of `c : ι → ℤ` is equivalent to `Finset.univ.gcd c = 1`. -/
theorem isPrimitiveWeights_iff_gcd_eq_one {c : ι → ℤ} :
    IsPrimitiveWeights c ↔ Finset.univ.gcd c = 1 := by
  refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun hg ↦
    let ⟨b, hb⟩ := exists_linear_comb_eq_finset_gcd Finset.univ c; ⟨b, hb.trans hg⟩⟩
  have hdvd : Finset.univ.gcd c ∣ (1 : ℤ) := hb ▸ Finset.dvd_sum fun i _ ↦
    dvd_mul_of_dvd_right (Finset.gcd_dvd (Finset.mem_univ i)) _
  have hnn : 0 ≤ Finset.univ.gcd c := Int.nonneg_of_normalize_eq_self Finset.normalize_gcd
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd) with h | h <;> omega

/-- Primitivity of `c : ι → ℤ` is equivalent to no natural prime dividing every `c i`. -/
theorem isPrimitiveWeights_iff_forall_prime_not_dvd {c : ι → ℤ} :
    IsPrimitiveWeights c ↔ ∀ p : ℕ, Nat.Prime p → ¬ ∀ i : ι, (p : ℤ) ∣ c i := by
  rw [isPrimitiveWeights_iff_gcd_eq_one]
  refine ⟨fun hg p hp hdvd ↦ hp.not_dvd_one (Int.ofNat_dvd.mp (by
      rw [Nat.cast_one, ← hg]; exact Finset.dvd_gcd fun i _ ↦ hdvd i)), fun h ↦ ?_⟩
  have hnn : 0 ≤ Finset.univ.gcd c := Int.nonneg_of_normalize_eq_self Finset.normalize_gcd
  by_cases h0 : Finset.univ.gcd c = 0
  · exact (h 2 Nat.prime_two fun i ↦ by
      simp [zero_dvd_iff.mp (h0 ▸ Finset.gcd_dvd (Finset.mem_univ i))]).elim
  · have h1 : (Finset.univ.gcd c).natAbs = 1 := by
      by_contra hne1; obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
      exact h p hp fun i ↦ (Int.natCast_dvd.mpr hpdvd).trans (Finset.gcd_dvd (Finset.mem_univ i))
    omega

/-- When `∑ i, b i * c i = 1`, `relationCharSection b` is a right inverse of `relationChar c`. -/
theorem relationChar_comp_section {c b : ι → ℤ} (hb : ∑ i : ι, b i * c i = 1) :
    (relationChar c).comp (relationCharSection b) = MonoidHom.id Circle :=
  MonoidHom.ext fun u ↦ by
    change ∏ i : ι, (u ^ (b i)) ^ (c i) = u
    simp_rw [← zpow_mul]; rw [prod_zpow_eq_zpow_sum Finset.univ u, hb, zpow_one]

/-- Lifting `t ∈ relationSubtorus c` (primitive `c`) to real angles `x` with `∑ c_i x_i = 0`. -/
theorem exists_real_lift_sum_zero {c : ι → ℤ} (hc : IsPrimitiveWeights c)
    {t : ι → Circle} (ht : t ∈ relationSubtorus c) :
    ∃ x : ι → ℝ, (∀ i, Circle.exp (x i) = t i) ∧ ∑ i : ι, (c i : ℝ) * x i = 0 := by
  obtain ⟨b, hb⟩ := hc; let x₀ : ι → ℝ := fun i ↦ Complex.arg (t i : ℂ)
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.mp (show Circle.exp (∑ i : ι, (c i : ℝ) * x₀ i) = 1 by
    rw [circle_exp_sum]
    simpa [Circle.exp_intCast_mul, x₀, Circle.exp_arg] using mem_relationSubtorus_iff.mp ht)
  refine ⟨fun i ↦ x₀ i - (m * b i : ℤ) * (2 * Real.pi), fun i ↦ by
    simp only [sub_eq_add_neg, Circle.exp_add, Circle.exp_arg, x₀]
    rw [show -(↑(m * b i) * (2 * Real.pi)) = ((-(m * b i) : ℤ) : ℝ) * (2 * Real.pi) by
      push_cast; ring, Circle.exp_int_mul_two_pi, mul_one], ?_⟩
  have hbc : (∑ i : ι, (c i : ℝ) * (b i : ℝ)) = 1 := by
    exact_mod_cast (show ∑ i : ι, (c i : ℤ) * b i = 1 by simpa [mul_comm] using hb)
  have hrew : ∑ i : ι, (c i : ℝ) * (x₀ i - (m * b i : ℤ) * (2 * Real.pi)) =
      (∑ i : ι, (c i : ℝ) * x₀ i) - (m : ℝ) * (2 * Real.pi) * ∑ i : ι, (c i : ℝ) * (b i : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
  rw [hrew, hm, hbc]; ring

/-- When `c : ι → ℤ` is primitive, `relationSubtorus c` is path-connected. -/
theorem pathConnectedSpace_relationSubtorus {c : ι → ℤ} (hc : IsPrimitiveWeights c) :
    PathConnectedSpace (relationSubtorus c) := by
  have hjoin : ∀ t : relationSubtorus c, Joined (1 : relationSubtorus c) t := fun t ↦ by
    obtain ⟨x, hxexp, hxsum⟩ := exists_real_lift_sum_zero hc t.2
    refine ⟨{
      toFun := fun s ↦ ⟨fun i ↦ Circle.exp ((s : ℝ) * x i), by
        rw [mem_relationSubtorus_iff]
        have h : ∏ i : ι, Circle.exp ((s : ℝ) * x i) ^ (c i) =
            Circle.exp ((s : ℝ) * ∑ i : ι, (c i : ℝ) * x i) := by
          rw [Finset.mul_sum, circle_exp_sum]
          exact Finset.prod_congr rfl fun i _ ↦ by rw [← Circle.exp_intCast_mul]; congr 1; ring
        rw [h, hxsum, mul_zero, Circle.exp_zero]⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun i ↦
          Circle.exp.continuous.comp (continuous_subtype_val.mul continuous_const)) _
      source' := Subtype.ext (funext fun _ ↦ by simp)
      target' := Subtype.ext (funext fun i ↦ by simp [hxexp i]) }⟩
  exact ⟨⟨1⟩, fun x y ↦ (hjoin x).symm.trans (hjoin y)⟩

/-- When `c : ι → ℤ` is primitive, `relationSubtorus c` is connected in `(ι → Circle)`. -/
theorem isConnected_relationSubtorus {c : ι → ℤ} (hc : IsPrimitiveWeights c) :
    IsConnected (relationSubtorus c : Set (ι → Circle)) :=
  have := pathConnectedSpace_relationSubtorus hc; isConnected_iff_connectedSpace.mpr inferInstance

/-- The linear functional $u \mapsto \sum_i c_i u_i$ on $\mathbb{Z}^\iota$. -/
def relationLinearForm (c : ι → ℤ) : (ι → ℤ) →ₗ[ℤ] ℤ where
  toFun u := ∑ i : ι, c i * u i
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r u := by simp [Finset.mul_sum, mul_left_comm]

/-- The $\mathbb{Z}$-submodule $\ker(u \mapsto \sum_i c_i u_i) \le \mathbb{Z}^\iota$. -/
def relationKernel (c : ι → ℤ) : Submodule ℤ (ι → ℤ) := LinearMap.ker (relationLinearForm c)

@[simp, grind =] theorem mem_relationKernel_iff {c : ι → ℤ} {u : ι → ℤ} :
    u ∈ relationKernel c ↔ ∑ i : ι, c i * u i = 0 := Iff.rfl

/-- If `∑ i, c i * α i j = 0` for all `j`, the torus image lies in `relationSubtorus c`. -/
theorem range_weightLinearMap_circleTorusHom_le {κ : Type*} [Fintype κ] {α : ι → κ → ℤ}
    {c : ι → ℤ} (hrel : ∀ j : κ, ∑ i : ι, c i * α i j = 0) :
    (weightLinearMap α).circleTorusHom.range ≤ relationSubtorus c := by
  rintro _ ⟨s, rfl⟩; rw [mem_relationSubtorus_iff]
  have h1 : ∏ i : ι, ((weightLinearMap α).circleTorusHom s i) ^ (c i) =
      ∏ i : ι, ∏ j : κ, (s j) ^ (c i * α i j) := Finset.prod_congr rfl fun i _ ↦ by
    rw [weightLinearMap_circleTorusHom_apply]
    exact (map_prod (zpowGroupHom (c i) : Circle →* Circle) _ _).trans (Finset.prod_congr rfl
      fun j _ ↦ by change ((s j) ^ (α i j)) ^ (c i) = _; rw [← zpow_mul, mul_comm])
  rw [h1, Finset.prod_comm]
  simp [Finset.prod_congr rfl fun j _ ↦ prod_zpow_eq_zpow_sum Finset.univ (s j) _, hrel]

/-- Primitive `c` and `range (weightLinearMap α) = relationKernel c` yield `relationSubtorus c`. -/
theorem range_weightLinearMap_circleTorusHom_eq {κ : Type*} [Fintype κ] {α : ι → κ → ℤ}
    {c : ι → ℤ} (hc : IsPrimitiveWeights c)
    (hrange : LinearMap.range (weightLinearMap α) = relationKernel c) :
    (weightLinearMap α).circleTorusHom.range = relationSubtorus c := by
  classical
  have hrel : ∀ j : κ, ∑ i : ι, c i * α i j = 0 := fun j ↦ by
    have hmem : weightLinearMap α (Pi.classicalSingle j 1) ∈ relationKernel c :=
      hrange ▸ LinearMap.mem_range_self _ _
    simpa only [mem_relationKernel_iff, weightLinearMap_classicalSingle] using hmem
  refine le_antisymm (range_weightLinearMap_circleTorusHom_le hrel) fun t ht ↦ ?_
  obtain ⟨b, hb⟩ := hc; obtain ⟨x, hxexp, hxsum⟩ := exists_real_lift_sum_zero ⟨b, hb⟩ ht
  have hw : ∀ i : ι, ∃ w : κ → ℤ,
      weightLinearMap α w = Pi.classicalSingle i 1 - c i • b := fun i ↦ by
    rw [← LinearMap.mem_range, hrange, mem_relationKernel_iff]
    change ∑ r : ι, c r * (Pi.classicalSingle i (1 : ℤ) r - c i * b r) = 0
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i (fun r _ hr ↦ by simp [hr]) (by simp)]
    have h2 : ∑ r : ι, c r * (c i * b r) = c i * ∑ r : ι, b r * c r := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp [h2, hb]
  choose w hw using hw
  refine ⟨fun j ↦ Circle.exp (∑ i : ι, x i * (w i j : ℝ)), funext fun r ↦ ?_⟩
  rw [weightLinearMap_circleTorusHom_apply]
  have hprod : ∏ j : κ, (Circle.exp (∑ i : ι, x i * (w i j : ℝ))) ^ (α r j) =
      Circle.exp (∑ j : κ, (α r j : ℝ) * ∑ i : ι, x i * (w i j : ℝ)) := by
    rw [circle_exp_sum]; exact Finset.prod_congr rfl fun _ _ ↦ (Circle.exp_intCast_mul _ _).symm
  have hswap : ∑ j : κ, (α r j : ℝ) * ∑ i : ι, x i * (w i j : ℝ) =
      ∑ i : ι, x i * ((Pi.classicalSingle i (1 : ℤ) r - c i * b r : ℤ) : ℝ) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show ∑ j : κ, (α r j : ℝ) * (x i * (w i j : ℝ)) =
        x i * ∑ j : κ, (w i j : ℝ) * (α r j : ℝ) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    exact congrArg (x i * ·) (by exact_mod_cast (show (∑ j, w i j * α r j) =
      Pi.classicalSingle i 1 r - c i * b r by
        simpa [weightLinearMap_apply] using congrFun (hw i) r))
  rw [hprod, hswap]; push_cast; simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single r (fun i _ hi ↦ by
    rw [Pi.classicalSingle_eq_of_ne (Ne.symm hi)]; simp) (by simp)]
  have h3 : ∑ i : ι, x i * ((c i : ℝ) * (b r : ℝ)) = (∑ i : ι, (c i : ℝ) * x i) * (b r : ℝ) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp [h3, hxsum, hxexp r]
end RelationSubtorus

section GeneralPositionWeights
/-- `α : Fin n → Fin k → ℤ` is in general position if every `k`-subset is `ℤ`-independent. -/
def IsGeneralPositionWeights {n k : ℕ} (α : Fin n → Fin k → ℤ) : Prop :=
  ∀ S : Finset (Fin n), S.card = k → LinearIndependent ℤ (fun i : S ↦ α i.1)

lemma isGeneralPositionWeights_def {n k : ℕ} (α : Fin n → Fin k → ℤ) :
    IsGeneralPositionWeights α =
      ∀ S : Finset (Fin n), S.card = k → LinearIndependent ℤ (fun i : S ↦ α i.1) := rfl

/-- In complexity one, general position forces every nonzero relation `∑ c_i • α_i = 0` nonzero. -/
theorem forall_ne_zero_of_isGeneralPositionWeights {k : ℕ} {α : Fin (k + 1) → Fin k → ℤ}
    (hgp : IsGeneralPositionWeights α) {c : Fin (k + 1) → ℤ} (hc0 : c ≠ 0)
    (hrel : ∑ i : Fin (k + 1), c i • α i = 0) : ∀ i : Fin (k + 1), c i ≠ 0 := by
  intro i₀ hi₀; apply hc0; let S : Finset (Fin (k + 1)) := Finset.univ.erase i₀
  have hsum : ∑ i : S, c i.1 • α i.1 = 0 := by
    rw [Finset.univ_eq_attach, Finset.sum_attach S fun i ↦ c i • α i]
    have h2 := Finset.add_sum_erase Finset.univ (fun i ↦ c i • α i) (Finset.mem_univ i₀)
    rw [hi₀, zero_smul, zero_add] at h2; exact h2.trans hrel
  have hzero := (Fintype.linearIndependent_iff.mp (hgp S (by simp [S]))) (fun i : S ↦ c i.1) hsum
  ext i; by_cases hi : i = i₀
  · exact hi ▸ hi₀
  · exact hzero ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩

/-- Converse criterion: if every relation scales into a nowhere-vanishing `c`, `α` is general. -/
theorem isGeneralPositionWeights_of_relation_unique {k : ℕ} {α : Fin (k + 1) → Fin k → ℤ}
    {c : Fin (k + 1) → ℤ} (hcne : ∀ i, c i ≠ 0)
    (huniq : ∀ d : Fin (k + 1) → ℤ, ∑ i, d i • α i = 0 →
      ∃ r s : ℤ, r ≠ 0 ∧ r • d = s • c) : IsGeneralPositionWeights α := by
  intro S hScard; obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (k + 1), i₀ ∉ S := by
    by_contra h; push Not at h; have : S.card = k + 1 := by simp [Finset.eq_univ_iff_forall.mpr h]
    omega
  rw [Fintype.linearIndependent_iff]; intro g hg
  let d : Fin (k + 1) → ℤ := fun i ↦ if hi : i ∈ S then g ⟨i, hi⟩ else 0
  have hd : ∑ i : Fin (k + 1), d i • α i = 0 := by
    rw [(Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ by simp [d, hi]).symm,
      ← Finset.sum_attach S fun i ↦ d i • α i]
    exact (Finset.sum_congr rfl fun i _ ↦ by simp [d, i.2]).trans hg
  obtain ⟨r, s, hr0, hrs⟩ := huniq d hd
  have hs0 : s = 0 := by
    have h0 := congrFun hrs i₀; simp [d, hi₀] at h0; exact h0.resolve_right (hcne i₀)
  intro i; have hi := congrFun hrs i.1; simp only [Pi.smul_apply, smul_eq_mul, hs0, zero_mul] at hi
  simpa [d, i.2] using (mul_eq_zero.mp hi).resolve_left hr0
end GeneralPositionWeights

/-! ### 3. General-position quotient homeomorphism `ℂ^m / T_c ≃ₜ H_m × ℂ` -/
section GeneralPositionQuotient
/-- Unit phase `z / ‖z‖` in `Circle` for a nonzero complex number `z : ℂ`. -/
noncomputable def unitPhase (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), by
    change z / (‖z‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
    exact div_self (norm_ne_zero_iff.mpr hz)⟩

@[simp, grind =] lemma coe_unitPhase (z : ℂ) (hz : z ≠ 0) :
    (unitPhase z hz : ℂ) = z / (‖z‖ : ℂ) := rfl

lemma norm_mul_coe_unitPhase (z : ℂ) (hz : z ≠ 0) : (‖z‖ : ℂ) * (unitPhase z hz : ℂ) = z := by
  rw [coe_unitPhase, mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hz)]

lemma unitPhase_circle_smul (u : Circle) {z : ℂ} (hz : z ≠ 0) :
    unitPhase ((u : ℂ) * z) (mul_ne_zero (Circle.coe_ne_zero u) hz) = u * unitPhase z hz :=
  Subtype.ext (by
    change ((u : ℂ) * z) / (‖(u : ℂ) * z‖ : ℂ) = (u : ℂ) * (z / (‖z‖ : ℂ))
    rw [norm_mul, Circle.norm_coe, one_mul, mul_div_assoc])

private lemma unitPhase_ratio_smul {z₁ z₂ : ℂ} (hnorm : ‖z₁‖ = ‖z₂‖)
    (h1 : z₁ ≠ 0) (h2 : z₂ ≠ 0) :
    ((unitPhase z₁ h1 * (unitPhase z₂ h2)⁻¹ : Circle) : ℂ) * z₂ = z₁ := by
  have hinv : (((unitPhase z₂ h2)⁻¹ : Circle) : ℂ) = (z₂ / (‖z₂‖ : ℂ))⁻¹ := by simp
  change (unitPhase z₁ h1 : ℂ) * ((unitPhase z₂ h2)⁻¹ : Circle) * z₂ = z₁
  rw [coe_unitPhase, hinv, ← hnorm]
  have hr : (‖z₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h1)
  field_simp [hr, h2]

private lemma circle_zpow_surjective {k : ℤ} (hk : k ≠ 0) :
    Function.Surjective (fun u : Circle ↦ u ^ k) := fun w ↦
  ⟨Circle.exp ((w : ℂ).arg / (k : ℝ)), by
    change Circle.exp ((w : ℂ).arg / (k : ℝ)) ^ k = w
    rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hk), Circle.exp_arg]⟩

/-- First coordinate `v ∈ ZeroSumSpace m` of the invariant map, `z ↦ (‖z i‖ - avg ‖z‖)`. -/
noncomputable def generalPositionFst {m : ℕ} (hm : 0 < m) (z : Fin m → ℂ) : ZeroSumSpace m :=
  ⟨fun i ↦ ‖z i‖ - finAvg (fun j ↦ ‖z j‖), sum_sub_finAvg hm _⟩

@[simp] lemma generalPositionFst_apply {m : ℕ} (hm : 0 < m) (z : Fin m → ℂ) (i : Fin m) :
    (generalPositionFst hm z).1 i = ‖z i‖ - finAvg (fun j ↦ ‖z j‖) := rfl

/-- Second coordinate of $\Phi$: $\rho(z)\prod_i (z_i/\|z_i\|)^{c_i}$ if nonzero, else $0$. -/
noncomputable def generalPositionSnd {m : ℕ} (hm : 0 < m) (c : Fin m → ℤ) (z : Fin m → ℂ) : ℂ :=
  if h : ∀ i : Fin m, z i ≠ 0 then ((finMin hm (fun i ↦ ‖z i‖) : ℝ) : ℂ) *
    ((∏ i : Fin m, (unitPhase (z i) (h i)) ^ (c i) : Circle) : ℂ) else 0

/-- Explicit $T_c$-invariant map $\Phi : \mathbb{C}^m \to H_m \times \mathbb{C}$ for `0 < m`. -/
noncomputable def generalPositionMap {m : ℕ} (hm : 0 < m) (c : Fin m → ℤ) (z : Fin m → ℂ) :
    ZeroSumSpace m × ℂ := (generalPositionFst hm z, generalPositionSnd hm c z)

/-- Modulus of `generalPositionSnd hm c z` is unconditionally `finMin hm (fun i ↦ ‖z i‖)`. -/
@[simp] theorem norm_generalPositionSnd {m : ℕ} (hm : 0 < m) (c : Fin m → ℤ) (z : Fin m → ℂ) :
    ‖generalPositionSnd hm c z‖ = finMin hm (fun i ↦ ‖z i‖) := by
  unfold generalPositionSnd; split_ifs with h
  · rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg ((le_finMin_iff hm).mpr fun _ ↦ norm_nonneg _)]
  · push Not at h; obtain ⟨i, hi⟩ := h; rw [norm_zero]
    exact (finMin_eq_of_le_of_exists hm (fun _ ↦ norm_nonneg _) ⟨i, by simp [hi]⟩).symm

/-- Exact norm-recovery identity determining `‖z i‖` from `generalPositionMap hm c z`. -/
theorem norm_eq_of_generalPositionMap {m : ℕ} (hm : 0 < m) (c : Fin m → ℤ) (z : Fin m → ℂ)
    (i : Fin m) : ‖z i‖ = ((generalPositionMap hm c z).1.1 i -
    finMin hm (generalPositionMap hm c z).1.1) + ‖(generalPositionMap hm c z).2‖ := by
  change ‖z i‖ = ((‖z i‖ - finAvg (fun j ↦ ‖z j‖)) -
      finMin hm (fun k ↦ ‖z k‖ - finAvg (fun j ↦ ‖z j‖))) + ‖generalPositionSnd hm c z‖
  rw [finMin_sub_const_real, norm_generalPositionSnd]; ring

/-- `generalPositionFst hm` is continuous. -/
@[fun_prop] theorem continuous_generalPositionFst {m : ℕ} (hm : 0 < m) :
    Continuous (generalPositionFst hm) := by unfold generalPositionFst; fun_prop

private lemma continuousAt_finsetProd_aux {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    (F : ι → X → ℂ) {x₀ : X} (h : ∀ i ∈ s, ContinuousAt (F i) x₀) :
    ContinuousAt (fun x ↦ ∏ i ∈ s, F i x) x₀ :=
  Finset.cons_induction (fun _ ↦ by simpa using continuousAt_const) (fun a t ha ih h ↦ by
    rw [show (fun x ↦ ∏ i ∈ t.cons a ha, F i x) = fun x ↦ F a x * ∏ i ∈ t, F i x from
      funext fun x ↦ Finset.prod_cons ha]
    exact (h a (Finset.mem_cons_self a t)).mul
      (ih fun i hi ↦ h i (Finset.mem_cons.mpr (Or.inr hi)))) s h

/-- `generalPositionSnd hm c` is continuous everywhere on `Fin m → ℂ`. -/
@[fun_prop] theorem continuous_generalPositionSnd {m : ℕ} (hm : 0 < m) (c : Fin m → ℤ) :
    Continuous (generalPositionSnd hm c) := by
  rw [continuous_iff_continuousAt]; intro z₀; by_cases h₀ : ∀ i : Fin m, z₀ i ≠ 0
  · have hUopen : IsOpen {z : Fin m → ℂ | ∀ i : Fin m, z i ≠ 0} := by
      rw [show {z : Fin m → ℂ | ∀ i : Fin m, z i ≠ 0} = ⋂ i : Fin m, {z | z i ≠ 0} by ext; simp]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_ne.preimage (continuous_apply i)
    have heq : generalPositionSnd hm c =ᶠ[nhds z₀] fun z ↦
        ((finMin hm (fun i ↦ ‖z i‖) : ℝ) : ℂ) * ∏ i : Fin m, (z i / (‖z i‖ : ℂ)) ^ (c i) := by
      filter_upwards [hUopen.mem_nhds h₀] with z hz
      change (if h : ∀ i, z i ≠ 0 then _ else 0) = _; rw [dite_eq_left hz]; congr 1
      change Circle.coeHom (∏ i : Fin m, (unitPhase (z i) (hz i)) ^ (c i)) = _
      rw [map_prod Circle.coeHom]
      exact Finset.prod_congr rfl fun i _ ↦ Metric.unitSphere.coe_zpow _ (c i)
    have hρ : Continuous (fun z : Fin m → ℂ ↦ ((finMin hm (fun i ↦ ‖z i‖) : ℝ) : ℂ)) := by fun_prop
    refine ContinuousAt.congr (hρ.continuousAt.mul
      (continuousAt_finsetProd_aux Finset.univ _ fun i _ ↦ ?_)) heq.symm
    exact ContinuousAt.comp (g := fun w : ℂ ↦ w ^ (c i)) (continuousAt_zpow₀ _ (c i)
      (Or.inl (div_ne_zero (h₀ i) (by exact_mod_cast norm_ne_zero_iff.mpr (h₀ i)))))
      ((continuous_apply i).continuousAt.div (Complex.continuous_ofReal.comp
        (continuous_norm.comp (continuous_apply i))).continuousAt
        (by exact_mod_cast norm_ne_zero_iff.mpr (h₀ i)))
  · have hval : generalPositionSnd hm c z₀ = 0 := by
      unfold generalPositionSnd; exact dite_eq_right h₀
    rw [ContinuousAt, hval, tendsto_zero_iff_norm_tendsto_zero]
    have hc := (by fun_prop : Continuous fun z : Fin m → ℂ ↦ finMin hm (fun i ↦ ‖z i‖)).continuousAt
      (x := z₀)
    have hnorm0 : finMin hm (fun i ↦ ‖z₀ i‖) = 0 := by
      rw [← norm_generalPositionSnd hm c z₀, hval, norm_zero]
    rw [ContinuousAt, hnorm0] at hc; simpa only [norm_generalPositionSnd] using hc

/-- `generalPositionMap hm c` is continuous on `Fin m → ℂ`. -/
@[fun_prop] theorem continuous_generalPositionMap {m : ℕ} (hm : 0 < m) (c : Fin m → ℤ) :
    Continuous (generalPositionMap hm c) :=
  (continuous_generalPositionFst hm).prodMk (continuous_generalPositionSnd hm c)

/-- `generalPositionMap hm c` is invariant under the action of `relationSubtorus c`. -/
@[simp] theorem generalPositionMap_smul {m : ℕ} (hm : 0 < m) {c : Fin m → ℤ}
    (t : relationSubtorus c) (z : Fin m → ℂ) :
    generalPositionMap hm c (t • z) = generalPositionMap hm c z := by
  have hnorm : ∀ i : Fin m, ‖(t • z) i‖ = ‖z i‖ := fun i ↦ by
    change ‖(t.1 i : ℂ) * z i‖ = ‖z i‖; rw [norm_mul, Circle.norm_coe, one_mul]
  refine Prod.ext (Subtype.ext (funext fun _ ↦ by simp [generalPositionMap, hnorm])) ?_
  change generalPositionSnd hm c (t • z) = generalPositionSnd hm c z; unfold generalPositionSnd
  have hiff : (∀ i, (t • z) i ≠ 0) ↔ ∀ i, z i ≠ 0 := forall_congr' fun i ↦ by
    change (t.1 i : ℂ) * z i ≠ 0 ↔ z i ≠ 0
    exact ⟨fun h hz ↦ h (by rw [hz, mul_zero]), mul_ne_zero (Circle.coe_ne_zero _)⟩
  by_cases h2 : ∀ i, z i ≠ 0
  · have h1 := hiff.mpr h2; rw [dite_eq_left h1, dite_eq_left h2]; congr 1
    · simp_rw [hnorm]
    · congr 1; have hp : ∀ i, unitPhase ((t • z) i) (h1 i) = t.1 i * unitPhase (z i) (h2 i) :=
        fun i ↦ unitPhase_circle_smul (t.1 i) (h2 i)
      simp_rw [hp, mul_zpow, Finset.prod_mul_distrib]; rw [mem_relationSubtorus_iff.mp t.2, one_mul]
  · rw [dite_eq_right (fun h ↦ h2 (hiff.mp h)), dite_eq_right h2]

/-- When `∀ i, c i ≠ 0`, `generalPositionMap hm c` separates `relationSubtorus c`-orbits. -/
theorem generalPositionMap_eq_iff_orbitRel {m : ℕ} (hm : 0 < m) {c : Fin m → ℤ}
    (hc : ∀ i : Fin m, c i ≠ 0) {z₁ z₂ : Fin m → ℂ} :
    generalPositionMap hm c z₁ = generalPositionMap hm c z₂ ↔
      MulAction.orbitRel (relationSubtorus c) (Fin m → ℂ) z₁ z₂ := by
  refine ⟨fun heq ↦ ?_, fun ⟨t, ht⟩ ↦ ht ▸ generalPositionMap_smul hm t z₂⟩
  have hnorm : ∀ i : Fin m, ‖z₁ i‖ = ‖z₂ i‖ := fun i ↦ by
    rw [norm_eq_of_generalPositionMap hm c z₁ i, norm_eq_of_generalPositionMap hm c z₂ i, heq]
  by_cases h1 : ∀ i : Fin m, z₁ i ≠ 0
  · have h2 : ∀ i, z₂ i ≠ 0 := fun i ↦ norm_ne_zero_iff.mp (hnorm i ▸ norm_ne_zero_iff.mpr (h1 i))
    have hρpos : 0 < finMin hm (fun i ↦ ‖z₁ i‖) :=
      let ⟨j, hj⟩ := exists_finMin_eq hm (fun i ↦ ‖z₁ i‖); hj ▸ norm_pos_iff.mpr (h1 j)
    have hprod_eq : (∏ i, (unitPhase (z₁ i) (h1 i)) ^ (c i)) =
        ∏ i, (unitPhase (z₂ i) (h2 i)) ^ (c i) := by
      have hsnd := congrArg Prod.snd heq
      simp only [generalPositionMap, generalPositionSnd, dite_eq_left h1, dite_eq_left h2] at hsnd
      rw [← show finMin hm (fun i ↦ ‖z₁ i‖) = finMin hm (fun i ↦ ‖z₂ i‖) by simp_rw [hnorm]] at hsnd
      exact Circle.coe_injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hρpos.ne') hsnd)
    refine ⟨⟨fun i ↦ unitPhase (z₁ i) (h1 i) * (unitPhase (z₂ i) (h2 i))⁻¹, by
      simp [mem_relationSubtorus_iff, mul_zpow, Finset.prod_mul_distrib,
        Finset.prod_inv_distrib, hprod_eq]⟩, funext fun i ↦ unitPhase_ratio_smul (hnorm i) _ _⟩
  · push Not at h1; obtain ⟨j, hj1⟩ := h1
    have hj2 : z₂ j = 0 := norm_eq_zero.mp (by rw [← hnorm j, hj1, norm_zero])
    let s : Fin m → Circle := fun i ↦ if hi : z₂ i = 0 then 1 else
      unitPhase (z₁ i) (norm_ne_zero_iff.mp (hnorm i ▸ norm_ne_zero_iff.mpr hi)) *
        (unitPhase (z₂ i) hi)⁻¹
    have hs_smul : ∀ i, (s i : ℂ) * z₂ i = z₁ i := fun i ↦ by
      by_cases hi : z₂ i = 0
      · simp [s, hi, norm_eq_zero.mp (by rw [hnorm i, hi, norm_zero])]
      · simp only [s, dite_eq_right hi]; exact unitPhase_ratio_smul (hnorm i) _ hi
    obtain ⟨u, hu⟩ := circle_zpow_surjective (hc j) (∏ i ∈ Finset.univ.erase j, (s i) ^ (c i))⁻¹
    let t : Fin m → Circle := fun i ↦ if i = j then u else s i
    refine ⟨⟨t, by
      rw [mem_relationSubtorus_iff, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        Finset.prod_congr rfl (g := fun i ↦ (s i) ^ (c i)) fun i hi ↦ by
          simp [t, Finset.ne_of_mem_erase hi]]
      simp only [t, ite_true, hu, inv_mul_cancel]⟩, funext fun i ↦ by
      change (t i : ℂ) * z₂ i = z₁ i; by_cases hij : i = j <;> simp [t, hij, hj1, hj2, hs_smul]⟩

/-- Whenever some weight `c i₀` is nonzero, `generalPositionMap hm c` is surjective. -/
theorem generalPositionMap_surjective {m : ℕ} (hm : 0 < m) {c : Fin m → ℤ}
    (hc : ∃ i₀ : Fin m, c i₀ ≠ 0) : Function.Surjective (generalPositionMap hm c) := by
  rintro ⟨v, w⟩; let r : Fin m → ℝ := fun i ↦ (v.1 i - finMin hm v.1) + ‖w‖
  have hrnn (i) : 0 ≤ r i := add_nonneg (sub_nonneg.mpr (finMin_le hm v.1 i)) (norm_nonneg w)
  have havg_r : finAvg r = -finMin hm v.1 + ‖w‖ := by
    rw [finAvg_def, show ∑ i : Fin m, r i = (m : ℝ) * (-finMin hm v.1 + ‖w‖) by
      simp only [r, Finset.sum_add_distrib, Finset.sum_sub_distrib, v.2, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hm.ne')]
  by_cases hw : w = 0
  · refine ⟨fun i ↦ (r i : ℂ), Prod.ext (Subtype.ext (funext fun i ↦ by
      have hn : ∀ j, ‖(r j : ℂ)‖ = r j := fun j ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (hrnn j)]
      simp only [generalPositionMap, generalPositionFst, hn, havg_r, r]; ring)) ?_⟩
    obtain ⟨j, hj⟩ := exists_finMin_eq hm v.1
    change generalPositionSnd hm c _ = w; unfold generalPositionSnd
    rw [dite_eq_right (fun h ↦ h j (by simp [r, hj, hw])), hw]
  · obtain ⟨i₀, hi₀⟩ := hc; obtain ⟨u, hu⟩ := circle_zpow_surjective hi₀ (unitPhase w hw)
    let phase : Fin m → Circle := fun i ↦ if i = i₀ then u else 1
    let z : Fin m → ℂ := fun i ↦ (r i : ℂ) * (phase i : ℂ)
    have hz_norm : ∀ i, ‖z i‖ = r i := fun i ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hrnn i), Circle.norm_coe, mul_one]
    have hr_pos : ∀ i, (r i : ℂ) ≠ 0 := fun i ↦ Complex.ofReal_ne_zero.mpr (by
      linarith [norm_pos_iff.mpr hw, finMin_le hm v.1 i])
    have hz_ne : ∀ i, z i ≠ 0 := fun i ↦ mul_ne_zero (hr_pos i) (Circle.coe_ne_zero _)
    refine ⟨z, Prod.ext (Subtype.ext (funext fun i ↦ by
      simp only [generalPositionMap, generalPositionFst, hz_norm, havg_r, r]; ring)) ?_⟩
    change generalPositionSnd hm c z = w; unfold generalPositionSnd; rw [dite_eq_left hz_ne]
    have hunit : ∀ i, unitPhase (z i) (hz_ne i) = phase i := fun i ↦
      Subtype.ext (by rw [coe_unitPhase, hz_norm i]; exact mul_div_cancel_left₀ _ (hr_pos i))
    have hprod : ∏ i, (unitPhase (z i) (hz_ne i)) ^ (c i) = unitPhase w hw := by
      simp_rw [hunit]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        Finset.prod_eq_one fun i hi ↦ by simp [phase, Finset.ne_of_mem_erase hi], mul_one]
      simp [phase, hu]
    rw [show finMin hm (fun i ↦ ‖z i‖) = ‖w‖ by simp_rw [hz_norm]; simp [r], hprod]
    exact norm_mul_coe_unitPhase w hw

private theorem isClosed_zeroSumSpace (m : ℕ) : IsClosed {v : Fin m → ℝ | ∑ i, v i = 0} :=
  isClosed_eq (by fun_prop) continuous_const

/-- `generalPositionMap hm c` is a proper map (compact preimages of compact sets). -/
theorem isProperMap_generalPositionMap {m : ℕ} (hm : 0 < m) (c : Fin m → ℤ) :
    IsProperMap (generalPositionMap hm c) := by
  have : LocallyCompactSpace (ZeroSumSpace m) := (isClosed_zeroSumSpace m).locallyCompactSpace
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨continuous_generalPositionMap hm c, fun K hK ↦ ?_⟩
  obtain ⟨R₁, hR₁⟩ := (hK.image (by fun_prop : Continuous fun p : ZeroSumSpace m × ℂ ↦ p.1.1))
    |>.isBounded.subset_closedBall 0
  obtain ⟨R₂, hR₂⟩ := (hK.image continuous_snd).isBounded.subset_closedBall 0
  refine Metric.isCompact_of_isClosed_isBounded
    (hK.isClosed.preimage (continuous_generalPositionMap hm c))
    (isBounded_iff_forall_norm_le.mpr ⟨2 * max R₁ 0 + max R₂ 0, fun z hz ↦ ?_⟩)
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i; rw [norm_eq_of_generalPositionMap hm c z i]
  have hv : ‖(generalPositionMap hm c z).1.1‖ ≤ max R₁ 0 :=
    (mem_closedBall_zero_iff.mp (hR₁ ⟨_, hz, rfl⟩)).trans (le_max_left _ _)
  have hw : ‖(generalPositionMap hm c z).2‖ ≤ max R₂ 0 :=
    (mem_closedBall_zero_iff.mp (hR₂ ⟨_, hz, rfl⟩)).trans (le_max_left _ _)
  obtain ⟨j, hj⟩ := exists_finMin_eq hm (generalPositionMap hm c z).1.1
  linarith [(le_abs_self _).trans ((norm_le_pi_norm _ i).trans hv),
    show -finMin hm (generalPositionMap hm c z).1.1 ≤ max R₁ 0 by
      rw [← hj]; exact (neg_le_abs _).trans ((norm_le_pi_norm _ j).trans hv)]

/-- Universal homeomorphism descending a surjective closed map whose fibers equal `s`. -/
noncomputable def quotientHomeoOfClosedMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Setoid X} {f : X → Y} (hf_cont : Continuous f) (hf_closed : IsClosedMap f)
    (hf_surj : Function.Surjective f) (hf_iff : ∀ x₁ x₂, f x₁ = f x₂ ↔ s.r x₁ x₂) :
    Quotient s ≃ₜ Y :=
  let e : Quotient s ≃ Y := Equiv.ofBijective (Quotient.lift f fun _ _ h ↦ (hf_iff _ _).mpr h)
    ⟨fun q₁ q₂ h ↦ Quotient.inductionOn₂ q₁ q₂ (fun _ _ hx ↦ Quotient.sound ((hf_iff _ _).mp hx)) h,
      fun y ↦ let ⟨x, hx⟩ := hf_surj y; ⟨Quotient.mk s x, hx⟩⟩
  { toEquiv := e, continuous_toFun := hf_cont.quotient_lift _
    continuous_invFun := continuous_iff_isClosed.mpr fun C hC ↦ by
      have himg : f '' (Quotient.mk s ⁻¹' C) = e '' C := by
        ext y; exact ⟨fun ⟨x, hx, hfx⟩ ↦ ⟨Quotient.mk s x, hx, hfx⟩, fun ⟨q, hq, heq⟩ ↦
          Quotient.inductionOn q (fun x hx hfx ↦ ⟨x, hx, hfx⟩) hq heq⟩
      change IsClosed ((e.symm : Y → Quotient s) ⁻¹' C)
      rw [show (e.symm : Y → Quotient s) ⁻¹' C = e '' C by ext; simp, ← himg]
      exact hf_closed _ (hC.preimage continuous_quot_mk) }

/-- General-position orbit-space homeomorphism onto `ZeroSumSpace m × ℂ`. -/
noncomputable def quotientRelationSubtorusHomeo {m : ℕ} (hm : 0 < m) {c : Fin m → ℤ}
    (hc : ∀ i : Fin m, c i ≠ 0) :
    MulAction.orbitRel.Quotient (relationSubtorus c) (Fin m → ℂ) ≃ₜ ZeroSumSpace m × ℂ :=
  quotientHomeoOfClosedMap (continuous_generalPositionMap hm c)
    (isProperMap_generalPositionMap hm c).isClosedMap
    (generalPositionMap_surjective hm ⟨⟨0, hm⟩, hc ⟨0, hm⟩⟩)
    (fun _ _ ↦ generalPositionMap_eq_iff_orbitRel hm hc)

/-- Homeomorphism identifying `ℂ` with `Fin 2 → ℝ` via real and imaginary parts. -/
noncomputable def complexHomeoFinTwo : ℂ ≃ₜ (Fin 2 → ℝ) where
  toFun z := ![z.re, z.im]; invFun v := (v 0 : ℂ) + (v 1 : ℂ) * Complex.I
  left_inv z := Complex.re_add_im z
  right_inv v := by ext i; fin_cases i <;> simp
  continuous_toFun := continuous_pi fun i ↦ by
    fin_cases i <;> [exact Complex.continuous_re; exact Complex.continuous_im]
  continuous_invFun := by fun_prop

/-- Linear homeomorphism identifying `ZeroSumSpace m × ℂ` with `Fin (m + 1) → ℝ` for `0 < m`. -/
noncomputable def zeroSumProdComplexHomeoFin {m : ℕ} (hm : 0 < m) :
    ZeroSumSpace m × ℂ ≃ₜ (Fin (m + 1) → ℝ) :=
  ((zeroSumSpaceHomeoFin hm).prodCongr complexHomeoFinTwo).trans ((Fin.appendHomeomorph (m - 1) 2)
    |>.trans (Homeomorph.piCongrLeft (Y := fun _ ↦ ℝ) (finCongr (by omega))))

/-- General-position orbit-space homeomorphism onto `Fin (m + 1) → ℝ`. -/
noncomputable def quotientRelationSubtorusHomeoFin {m : ℕ} (hm : 0 < m) {c : Fin m → ℤ}
    (hc : ∀ i : Fin m, c i ≠ 0) :
    MulAction.orbitRel.Quotient (relationSubtorus c) (Fin m → ℂ) ≃ₜ (Fin (m + 1) → ℝ) :=
  (quotientRelationSubtorusHomeo hm hc).trans (zeroSumProdComplexHomeoFin hm)

/-- General-position orbit-space homeomorphism onto `EuclideanSpace ℝ (Fin (m + 1))`. -/
noncomputable def quotientRelationSubtorusHomeoEuclidean {m : ℕ} (hm : 0 < m) {c : Fin m → ℤ}
    (hc : ∀ i : Fin m, c i ≠ 0) :
    MulAction.orbitRel.Quotient (relationSubtorus c) (Fin m → ℂ) ≃ₜ
      EuclideanSpace ℝ (Fin (m + 1)) :=
  (quotientRelationSubtorusHomeoFin hm hc).trans
    (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.toHomeomorph
end GeneralPositionQuotient

/-! ### 4. Full-torus quotient and split corner-sector homeomorphisms -/
section CornerSectorQuotient
/-- Equality of moduli in `ℂ` characterizes the `Circle`-orbit relation. -/
theorem nnnorm_eq_iff_circle_orbit {z₁ z₂ : ℂ} :
    ‖z₁‖₊ = ‖z₂‖₊ ↔ MulAction.orbitRel Circle ℂ z₁ z₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨u, hu⟩ ↦ hu ▸ Subtype.ext (by
    change ‖(u : ℂ) * z₂‖ = ‖z₂‖; rw [norm_mul, Circle.norm_coe, one_mul])⟩
  have hnorm : ‖z₁‖ = ‖z₂‖ := congrArg NNReal.toReal h
  by_cases hz₂ : z₂ = 0
  · exact ⟨1, by simp [norm_eq_zero.mp (by rw [hnorm, hz₂, norm_zero]), hz₂]⟩
  · have hz₁ : z₁ ≠ 0 := norm_ne_zero_iff.mp (hnorm ▸ norm_ne_zero_iff.mpr hz₂)
    exact ⟨unitPhase z₁ hz₁ * (unitPhase z₂ hz₂)⁻¹, unitPhase_ratio_smul hnorm hz₁ hz₂⟩

/-- Helper descending a continuous quotient map with a continuous right inverse `σ`. -/
noncomputable def quotientHomeoOfSection {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Setoid X} {f : X → Y} {σ : Y → X} (hf : Continuous f) (hσ : Continuous σ)
    (hinv : Function.RightInverse σ f) (hiff : ∀ x₁ x₂, f x₁ = f x₂ ↔ s.r x₁ x₂) :
    Quotient s ≃ₜ Y where
  toFun := Quotient.lift f fun _ _ h ↦ (hiff _ _).mpr h; invFun y := Quotient.mk s (σ y)
  left_inv q := Quotient.inductionOn q fun x ↦ Quotient.sound ((hiff _ _).mp (hinv (f x)))
  right_inv := hinv; continuous_toFun := hf.quotient_lift _
  continuous_invFun := continuous_quot_mk.comp hσ

/-- The quotient `ℂ / S¹` is homeomorphic to `NNReal` via `z ↦ ‖z‖₊`. -/
noncomputable def complexOrbitCircleHomeoNNReal :
    MulAction.orbitRel.Quotient Circle ℂ ≃ₜ NNReal :=
  quotientHomeoOfSection (σ := fun r : NNReal ↦ ((r : ℝ) : ℂ)) continuous_nnNorm (by fun_prop)
    (fun r ↦ Subtype.ext (by change ‖((r : ℝ) : ℂ)‖ = r; simp))
    (fun _ _ ↦ nnnorm_eq_iff_circle_orbit)

/-- For any index type `κ`, `(κ → ℂ) / (κ → Circle) ≃ₜ (κ → NNReal)` via coordinatewise modulus. -/
noncomputable def piComplexOrbitFullTorusHomeo (κ : Type*) :
    MulAction.orbitRel.Quotient (κ → Circle) (κ → ℂ) ≃ₜ (κ → NNReal) :=
  quotientHomeoOfSection (f := fun z i ↦ ‖z i‖₊) (σ := fun r i ↦ ((r i : ℝ) : ℂ))
    (by fun_prop) (by fun_prop)
    (fun r ↦ funext fun i ↦ Subtype.ext (by change ‖((r i : ℝ) : ℂ)‖ = r i; simp))
    (fun z₁ z₂ ↦ ⟨fun h ↦ by
      choose u hu using fun i ↦ nnnorm_eq_iff_circle_orbit.mp (congrFun h i)
      exact ⟨u, funext hu⟩,
      fun ⟨u, hu⟩ ↦ hu ▸ funext fun i ↦ nnnorm_eq_iff_circle_orbit.mpr ⟨u i, rfl⟩⟩)

/-- Number of nonzero coordinates $|\{i \in \iota \mid c_i \neq 0\}|$ of a weight vector `c`. -/
def supportCard {ι : Type*} [Fintype ι] (c : ι → ℤ) : ℕ := (Finset.univ.filter fun i ↦ c i ≠ 0).card

lemma supportCard_def {ι : Type*} [Fintype ι] (c : ι → ℤ) :
    supportCard c = (Finset.univ.filter fun i ↦ c i ≠ 0).card := rfl

/-- Corner depth $|\{i \in \iota \mid c_i = 0\}|$ (number of orthant factors) of `c`. -/
def cornerDepth {ι : Type*} [Fintype ι] (c : ι → ℤ) : ℕ := (Finset.univ.filter fun i ↦ c i = 0).card

lemma cornerDepth_def {ι : Type*} [Fintype ι] (c : ι → ℤ) :
    cornerDepth c = (Finset.univ.filter fun i ↦ c i = 0).card := rfl

/-- The nonzero support size and corner depth partition `Fintype.card ι`. -/
@[simp] theorem supportCard_add_cornerDepth {ι : Type*} [Fintype ι] (c : ι → ℤ) :
    supportCard c + cornerDepth c = Fintype.card ι := by
  rw [supportCard_def, cornerDepth_def]
  simpa [not_not] using Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := (c · ≠ 0))

/-- `cornerDepth c = 0` holds if and only if every weight `c i` is nonzero. -/
theorem cornerDepth_eq_zero_iff {ι : Type*} [Fintype ι] (c : ι → ℤ) :
    cornerDepth c = 0 ↔ ∀ i : ι, c i ≠ 0 := by simp [cornerDepth_def, Finset.filter_eq_empty_iff]

/-- `0 < cornerDepth c` holds if and only if some weight `c i` vanishes. -/
theorem cornerDepth_pos_iff {ι : Type*} [Fintype ι] (c : ι → ℤ) :
    0 < cornerDepth c ↔ ∃ i : ι, c i = 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, cornerDepth_eq_zero_iff]; push Not; rfl

/-- Coordinatewise modulus map `(Z → ℂ) → (Z → NNReal)` is proper for finite `Z`. -/
theorem isProperMap_piNNNorm {Z : Type*} [Finite Z] :
    IsProperMap (fun z : Z → ℂ ↦ fun j : Z ↦ ‖z j‖₊) := by
  have := Fintype.ofFinite Z; rw [isProperMap_iff_isCompact_preimage]
  refine ⟨by fun_prop, fun K hK ↦ ?_⟩
  obtain ⟨R, hR⟩ := (hK.image (by fun_prop : Continuous fun r : Z → NNReal ↦ fun j ↦ (r j : ℝ)))
    |>.isBounded.subset_closedBall 0
  refine Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage (by fun_prop))
    (isBounded_iff_forall_norm_le.mpr ⟨max R 0, fun z hz ↦
      (pi_norm_le_iff_of_nonneg (le_max_right _ _)).mpr fun j ↦
        ((le_abs_self _).trans ((norm_le_pi_norm _ j).trans
          (mem_closedBall_zero_iff.mp (hR ⟨_, hz, rfl⟩)))).trans (le_max_left _ _)⟩)

/-- Split orbit-space homeomorphism for `c : Fin n → ℤ` with `0 < supportCard c`. -/
noncomputable def quotientRelationSubtorusSplitHomeo {n : ℕ} (c : Fin n → ℤ)
    (hm : 0 < supportCard c) :
    MulAction.orbitRel.Quotient (relationSubtorus c) (Fin n → ℂ) ≃ₜ
      (Fin (supportCard c + 1) → ℝ) × ({i : Fin n // c i = 0} → NNReal) := by
  let S := {i : Fin n // c i ≠ 0}; let Z := {i : Fin n // c i = 0}
  have hcardS : Fintype.card S = supportCard c := by rw [supportCard_def, Fintype.card_subtype]
  let eS : Fin (supportCard c) ≃ S := (Fintype.equivFinOfCardEq hcardS).symm
  let cS : Fin (supportCard c) → ℤ := fun k ↦ c (eS k).1
  have hcS : ∀ k, cS k ≠ 0 := fun k ↦ (eS k).2
  let split : (Fin n → ℂ) ≃ₜ (Fin (supportCard c) → ℂ) × (Z → ℂ) :=
    { toFun := fun z ↦ (fun k ↦ z (eS k).1, fun j ↦ z j.1)
      invFun := fun p i ↦ if h : c i ≠ 0 then p.1 (eS.symm ⟨i, h⟩) else p.2 ⟨i, by omega⟩
      left_inv := fun _ ↦ funext fun i ↦ by by_cases h : c i ≠ 0 <;> simp [h]
      right_inv := fun _ ↦
        Prod.ext (funext fun k ↦ by simp [(eS k).2]) (funext fun j ↦ by simp [j.2])
      continuous_toFun := by fun_prop
      continuous_invFun := continuous_pi fun i ↦ by
        by_cases h : c i ≠ 0
        · convert (continuous_apply (eS.symm ⟨i, h⟩)).comp continuous_fst using 1
          ext; exact dite_eq_left h
        · convert (continuous_apply (⟨i, by omega⟩ : Z)).comp continuous_snd using 1
          ext; exact dite_eq_right h }
  let g1 := generalPositionMap hm cS; let g2 : (Z → ℂ) → (Z → NNReal) := fun z j ↦ ‖z j‖₊
  let f := (Prod.map g1 g2) ∘ split
  have hf_proper : IsProperMap f :=
    ((isProperMap_generalPositionMap hm cS).prodMap isProperMap_piNNNorm).comp split.isProperMap
  have hf_surj : Function.Surjective f :=
    ((generalPositionMap_surjective hm ⟨⟨0, hm⟩, hcS ⟨0, hm⟩⟩).prodMap fun r ↦
      ⟨fun j ↦ ((r j : ℝ) : ℂ), funext fun j ↦ Subtype.ext (by
        change ‖((r j : ℝ) : ℂ)‖ = r j; rw [Complex.norm_real, Real.norm_of_nonneg (r j).2])⟩).comp
      split.surjective
  have hprod_eq : ∀ t : Fin n → Circle,
      ∏ i : Fin n, (t i) ^ (c i) = ∏ k : Fin (supportCard c), (t (eS k).1) ^ (cS k) := fun t ↦ by
    have h1 : ∏ i ∈ Finset.univ.filter (c · ≠ 0), (t i) ^ (c i) = ∏ i : Fin n, (t i) ^ (c i) :=
      Finset.prod_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
        simp [show c i = 0 by simpa using hi]
    rw [← h1]; exact Finset.prod_bij (fun i hi ↦ eS.symm ⟨i, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ hab ↦ congrArg Subtype.val (eS.symm.injective hab))
      (fun k _ ↦ ⟨(eS k).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eS k).2⟩, by simp⟩)
      (fun _ _ ↦ by simp [cS])
  have hf_iff : ∀ z₁ z₂ : Fin n → ℂ, f z₁ = f z₂ ↔
      MulAction.orbitRel (relationSubtorus c) (Fin n → ℂ) z₁ z₂ := fun z₁ z₂ ↦ by
    rw [show (f z₁ = f z₂ ↔ g1 (split z₁).1 = g1 (split z₂).1 ∧ g2 (split z₁).2 = g2 (split z₂).2)
      from Prod.ext_iff, generalPositionMap_eq_iff_orbitRel hm hcS]
    refine ⟨fun ⟨⟨tS, htS⟩, htZ_norm⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ht ▸ ⟨⟨⟨fun k ↦ t.1 (eS k).1, by
        rw [mem_relationSubtorus_iff, ← hprod_eq]; exact mem_relationSubtorus_iff.mp t.2⟩,
      funext fun _ ↦ rfl⟩, funext fun j ↦ nnnorm_eq_iff_circle_orbit.mpr ⟨t.1 j.1, rfl⟩⟩⟩
    choose uZ huZ using fun j : Z ↦ nnnorm_eq_iff_circle_orbit.mp (congrFun htZ_norm j)
    let t : Fin n → Circle := fun i ↦
      if h : c i ≠ 0 then tS.1 (eS.symm ⟨i, h⟩) else uZ ⟨i, by omega⟩
    refine ⟨⟨t, by
      rw [mem_relationSubtorus_iff, hprod_eq,
        Finset.prod_congr rfl (g := fun k ↦ (tS.1 k) ^ (cS k)) fun k _ ↦ by simp [t, (eS k).2]]
      exact mem_relationSubtorus_iff.mp tS.2⟩, funext fun i ↦ ?_⟩
    by_cases h : c i ≠ 0
    · simpa [t, h, split, Subgroup.smul_def, Pi.smul_apply] using congrFun htS (eS.symm ⟨i, h⟩)
    · push Not at h; simpa [t, h, split] using huZ ⟨i, h⟩
  exact (quotientHomeoOfClosedMap hf_proper.continuous hf_proper.isClosedMap hf_surj hf_iff).trans
    ((zeroSumProdComplexHomeoFin hm).prodCongr (Homeomorph.refl _))

/-- Corner-sector homeomorphism onto `(Fin (m + 1) → ℝ) × (Fin (n - m) → NNReal)`. -/
noncomputable def quotientRelationSubtorusCornerHomeo {n : ℕ} (c : Fin n → ℤ)
    (hm : 0 < supportCard c) :
    MulAction.orbitRel.Quotient (relationSubtorus c) (Fin n → ℂ) ≃ₜ
      (Fin (supportCard c + 1) → ℝ) × (Fin (n - supportCard c) → NNReal) :=
  have hcardZ : Fintype.card {i : Fin n // c i = 0} = n - supportCard c := by
    have := supportCard_add_cornerDepth c; rw [Fintype.card_fin] at this
    rw [Fintype.card_subtype, ← cornerDepth_def]; omega
  (quotientRelationSubtorusSplitHomeo c hm).trans ((Homeomorph.refl _).prodCongr
    (Homeomorph.piCongrLeft (Y := fun _ ↦ NNReal) (Fintype.equivFinOfCardEq hcardZ)))

/-- Half-space homeomorphism `ℂ^n / T_c ≃ₜ (Fin n → ℝ) × NNReal` when `0 < supportCard c < n`. -/
noncomputable def quotientRelationSubtorusHalfSpaceHomeo {n : ℕ} (c : Fin n → ℤ)
    (hm : 0 < supportCard c) (hmn : supportCard c < n) :
    MulAction.orbitRel.Quotient (relationSubtorus c) (Fin n → ℂ) ≃ₜ (Fin n → ℝ) × NNReal :=
  ((quotientRelationSubtorusCornerHomeo c hm).trans
    (((Homeomorph.refl _).prodCongr (nnrealPowHomeoHalfSpace (Nat.sub_pos_of_lt hmn))).trans
      (Homeomorph.prodAssoc _ _ _).symm)).trans
    (((Fin.appendHomeomorph (supportCard c + 1) (n - supportCard c - 1)).trans
      (Homeomorph.piCongrLeft (Y := fun _ ↦ ℝ) (finCongr (by omega)))).prodCongr
      (Homeomorph.refl _))

/-- Special case `c = 0`: `relationSubtorus 0 = ⊤`, so the orbit space is `(Fin n → NNReal)`. -/
noncomputable def quotientRelationSubtorusZeroHomeo (n : ℕ) :
    MulAction.orbitRel.Quotient (relationSubtorus (0 : Fin n → ℤ)) (Fin n → ℂ) ≃ₜ
      (Fin n → NNReal) :=
  quotientHomeoOfSection (f := fun z i ↦ ‖z i‖₊) (σ := fun r i ↦ ((r i : ℝ) : ℂ))
    (by fun_prop) (by fun_prop)
    (fun r ↦ funext fun i ↦ Subtype.ext (by change ‖((r i : ℝ) : ℂ)‖ = r i; simp))
    (fun z₁ z₂ ↦ ⟨fun h ↦ by
      choose u hu using fun i ↦ nnnorm_eq_iff_circle_orbit.mp (congrFun h i)
      exact ⟨⟨u, by simp⟩, funext hu⟩,
      fun ⟨u, hu⟩ ↦ hu ▸ funext fun i ↦ nnnorm_eq_iff_circle_orbit.mpr ⟨u.1 i, rfl⟩⟩)

/-- Special case `c = 0` with `0 < n`: half-space homeomorphism `(Fin (n - 1) → ℝ) × NNReal`. -/
noncomputable def quotientRelationSubtorusZeroHalfSpaceHomeo {n : ℕ} (hn : 0 < n) :
    MulAction.orbitRel.Quotient (relationSubtorus (0 : Fin n → ℤ)) (Fin n → ℂ) ≃ₜ
      (Fin (n - 1) → ℝ) × NNReal :=
  (quotientRelationSubtorusZeroHomeo n).trans (nnrealPowHomeoHalfSpace hn)
end CornerSectorQuotient

/-! ### 5. Concrete positive and negative witnesses -/
section Witnesses
/-- Positive witness (`n = 2`, `c = ![1, -1]`): primitive with `cornerDepth = 0`. -/
theorem witness_one_neg_one : IsPrimitiveWeights (![1, -1] : Fin 2 → ℤ) ∧
    cornerDepth (![1, -1] : Fin 2 → ℤ) = 0 := ⟨⟨![1, 0], by decide⟩, by decide⟩

/-- Concrete general-position orbit-space homeomorphism for `n = 2, c = ![1, -1]`. -/
noncomputable def quotientRelationSubtorusOneNegOneHomeo :
    MulAction.orbitRel.Quotient (relationSubtorus (![1, -1] : Fin 2 → ℤ)) (Fin 2 → ℂ) ≃ₜ
      (Fin 3 → ℝ) :=
  quotientRelationSubtorusHomeoFin (by decide)
    ((cornerDepth_eq_zero_iff _).mp witness_one_neg_one.2)

/-- Non-vacuity witness: the orbit quotient for `c = ![1, -1]` is `Nontrivial`. -/
instance instNontrivialQuotientRelationSubtorusTwo :
    Nontrivial
      (MulAction.orbitRel.Quotient (relationSubtorus (![1, -1] : Fin 2 → ℤ)) (Fin 2 → ℂ)) :=
  quotientRelationSubtorusOneNegOneHomeo.symm.injective.nontrivial

/-- Positive witness (`n = 2`, `c = ![1, 1]`): `relationSubtorus ![1, 1]` is connected. -/
theorem isConnected_relationSubtorus_one_one :
    IsConnected (relationSubtorus (![1, 1] : Fin 2 → ℤ) : Set (Fin 2 → Circle)) :=
  isConnected_relationSubtorus ⟨![1, 0], by decide⟩

/-- Non-general-position witness (`n = 3`, `c = ![1, -1, 0]`): primitive, support 2, depth 1. -/
theorem witness_one_neg_one_zero : IsPrimitiveWeights (![1, -1, 0] : Fin 3 → ℤ) ∧
    supportCard (![1, -1, 0] : Fin 3 → ℤ) = 2 ∧ cornerDepth (![1, -1, 0] : Fin 3 → ℤ) = 1 :=
  ⟨⟨![1, 0, 0], by decide⟩, by decide, by decide⟩

/-- Concrete boundary-sector homeomorphism `(Fin 3 → ℂ) / T_{![1,-1,0]} ≃ₜ (Fin 3 → ℝ) × NNReal`. -/
noncomputable def quotientRelationSubtorusOneNegOneZeroHomeo :
    MulAction.orbitRel.Quotient (relationSubtorus (![1, -1, 0] : Fin 3 → ℤ)) (Fin 3 → ℂ) ≃ₜ
      (Fin 3 → ℝ) × NNReal :=
  quotientRelationSubtorusHalfSpaceHomeo (![1, -1, 0] : Fin 3 → ℤ)
    (by rw [witness_one_neg_one_zero.2.1]; decide) (by rw [witness_one_neg_one_zero.2.1]; decide)

/-- Negative witness (`c = 0` on `Fin 2`): non-primitive, `supportCard = 0`, `cornerDepth = 2`. -/
theorem witness_zero_two : ¬ IsPrimitiveWeights (0 : Fin 2 → ℤ) ∧
    supportCard (0 : Fin 2 → ℤ) = 0 ∧ cornerDepth (0 : Fin 2 → ℤ) = 2 :=
  ⟨fun ⟨_, hb⟩ ↦ by simp at hb, by decide, by decide⟩

/-- Negative witness (`c = ![2, 2]`): fails primitivity because `2` divides both weights. -/
theorem not_isPrimitiveWeights_two_two : ¬ IsPrimitiveWeights (![2, 2] : Fin 2 → ℤ) := by
  rw [isPrimitiveWeights_iff_forall_prime_not_dvd]; push Not
  exact ⟨2, Nat.prime_two, fun i ↦ by fin_cases i <;> decide⟩

/-- The element `![(-1 : Circle), 1]` lies in `relationSubtorus ![2, 2]`. -/
theorem neg_one_one_mem_relationSubtorus_two_two :
    (![(-1 : Circle), 1] : Fin 2 → Circle) ∈ relationSubtorus (![2, 2] : Fin 2 → ℤ) := by
  rw [mem_relationSubtorus_iff, Fin.prod_univ_two]; simp

/-- Sharpness witness: `relationSubtorus ![2, 2] ≠ relationSubtorus ![1, 1]`. -/
theorem relationSubtorus_two_two_ne_one_one :
    relationSubtorus (![2, 2] : Fin 2 → ℤ) ≠ relationSubtorus (![1, 1] : Fin 2 → ℤ) := by
  intro h; have hmem := h ▸ neg_one_one_mem_relationSubtorus_two_two
  rw [mem_relationSubtorus_iff, Fin.prod_univ_two] at hmem
  exact absurd (by simpa using congrArg Subtype.val hmem) (by norm_num : (-1 : ℂ) ≠ 1)

/-- Sharpness witness: non-primitive `relationSubtorus ![2, 2]` is disconnected. -/
theorem not_isConnected_relationSubtorus_two_two :
    ¬ IsConnected (relationSubtorus (![2, 2] : Fin 2 → ℤ) : Set (Fin 2 → Circle)) := by
  intro hconn; let f : (Fin 2 → Circle) → ℝ := fun t ↦ ((t 0 * t 1 : Circle) : ℂ).re
  have hcov : f '' (relationSubtorus (![2, 2] : Fin 2 → ℤ) : Set _) ⊆ Set.Ioi 0 ∪ Set.Iio 0 := by
    rintro _ ⟨t, ht, rfl⟩
    have hmem : (t 0) ^ (2 : ℤ) * (t 1) ^ (2 : ℤ) = 1 := by
      simpa [mem_relationSubtorus_iff, Fin.prod_univ_two] using ht
    have hmul : (t 0 * t 1) ^ (2 : ℕ) = 1 := by rw [mul_pow]; exact_mod_cast hmem
    have hsq : ((t 0 * t 1 : Circle) : ℂ) ^ 2 = 1 := by
      simpa [Circle.coe_pow] using congrArg Subtype.val hmul
    rcases sq_eq_one_iff.mp hsq with h1 | h1
    · left; change 0 < ((t 0 * t 1 : Circle) : ℂ).re; rw [h1]; norm_num
    · right; change ((t 0 * t 1 : Circle) : ℂ).re < 0; rw [h1]; norm_num
  have hfc : Continuous f := by fun_prop
  obtain ⟨r, _, hpos, hneg⟩ := hconn.isPreconnected.image f hfc.continuousOn
    (Set.Ioi 0) (Set.Iio 0) isOpen_Ioi isOpen_Iio hcov ⟨1, ⟨1, one_mem _, by simp [f]⟩, by norm_num⟩
    ⟨-1, ⟨![(-1 : Circle), 1], neg_one_one_mem_relationSubtorus_two_two, by simp [f]⟩, by norm_num⟩
  linarith [Set.mem_Ioi.mp hpos, Set.mem_Iio.mp hneg]
end Witnesses

end TopologicalSpace
