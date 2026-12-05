module

public import PaperLib.Analysis.Ultradifferentiable.PeriodicRoumieu.Banach
public import Mathlib.Analysis.LocallyConvex.StrongTopology
public import TauCeti.Analysis.LocallyConvex.CompactInductiveLimit
public import TauCeti.Analysis.LocallyConvex.FinalTopology

/-!
# Periodic Roumieu Silva Space and Strong Dual Equivalence

The periodic Roumieu algebra `PeriodicRoumieu ω n` equipped with its DFS inductive-limit locally
convex topology over the compact Banach steps `RoumieuBanach ω n k`, point-evaluation separation
(`SeparatingDual`, `T2Space`), bounded-set regularity (`isVonNBounded_periodicRoumieu_iff`),
and canonical strong-dual projective-limit equivalence (`periodicRoumieuStrongDualEquiv`).
-/

open Complex Filter Finset Function MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace Ultradifferentiable

@[expose] public section

/-! ### 4. Silva Space $\mathcal{E}_{\{\omega\}}(\mathbb{T}^n)$ and Strong Dual Equivalence -/

section SilvaSpace

/-- Periodic Roumieu ultradifferentiability predicate. -/
def IsPeriodicRoumieu (ω : ℝ → ℝ) {n : ℕ} (f : PeriodicTorus n → ℂ) : Prop :=
  ∃ (lam : ℝ) (C : ℝ), HasRoumieuBound ω lam f C

theorem isPeriodicRoumieu_def (ω : ℝ → ℝ) {n : ℕ} (f : PeriodicTorus n → ℂ) :
    IsPeriodicRoumieu ω f = ∃ (lam : ℝ) (C : ℝ), HasRoumieuBound ω lam f C := rfl

@[simp, grind =]
theorem isPeriodicRoumieu_iff (ω : ℝ → ℝ) {n : ℕ} (f : PeriodicTorus n → ℂ) :
    IsPeriodicRoumieu ω f ↔ ∃ (lam : ℝ) (C : ℝ), HasRoumieuBound ω lam f C := Iff.rfl

theorem IsPeriodicRoumieu.isSmoothTorus {ω : ℝ → ℝ} {n : ℕ} {f : PeriodicTorus n → ℂ}
    (hf : IsPeriodicRoumieu ω f) : IsSmoothTorus f := by rcases hf with ⟨_, _, h⟩; exact h.2.1

theorem IsPeriodicRoumieu.continuous {ω : ℝ → ℝ} {n : ℕ} {f : PeriodicTorus n → ℂ}
    (hf : IsPeriodicRoumieu ω f) : Continuous f := hf.isSmoothTorus.continuous

theorem isPeriodicRoumieu_iff_exists_nat {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {n : ℕ}
    {f : PeriodicTorus n → ℂ} :
    IsPeriodicRoumieu ω f ↔ ∃ (k : ℕ) (C : ℝ), HasRoumieuBound ω (k + 1 : ℝ) f C :=
  ⟨fun ⟨lam, C, hf⟩ ↦ ⟨Nat.ceil lam, C, hf.mono_lam hω ((Nat.le_ceil lam).trans (by linarith))⟩,
   fun ⟨k, C, hf⟩ ↦ ⟨k + 1, C, hf⟩⟩

theorem isPeriodicRoumieu_zero (ω : ℝ → ℝ) {n : ℕ} :
    IsPeriodicRoumieu ω (0 : PeriodicTorus n → ℂ) := ⟨1, 0, hasRoumieuBound_zero ω one_pos⟩

theorem isPeriodicRoumieu_one {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {n : ℕ} :
    IsPeriodicRoumieu ω (1 : PeriodicTorus n → ℂ) :=
  ⟨1, Real.exp (ω 1), one_pos, isSmoothTorus_one, (Real.exp_pos _).le, fun α x ↦ by
    rw [bmtMatrixSeq_eq_exp_youngConjugate]
    by_cases hα : α = 0
    · subst hα; simp only [partialDerivVec_zero, torusLift_apply, Pi.one_apply, norm_one,
        MultiIndex.degree_zero, Nat.cast_zero, zero_mul, inv_one, one_mul, youngConjugate_zero hω]
      rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    · have hne : α.degree ≠ 0 := by rwa [ne_eq, MultiIndex.degree_eq_zero_iff]
      have h0 : partialDerivVec ℝ α (torusLift (1 : PeriodicTorus n → ℂ)) x = 0 := by
        rw [partialDerivVec_def]; change iteratedFDeriv ℝ α.degree (fun _ ↦ (1 : ℂ)) x _ = 0
        rw [iteratedFDeriv_const_of_ne hne]; simp
      rw [h0, norm_zero]; positivity⟩

theorem IsPeriodicRoumieu.add {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {n : ℕ}
    {f g : PeriodicTorus n → ℂ} (hf : IsPeriodicRoumieu ω f) (hg : IsPeriodicRoumieu ω g) :
    IsPeriodicRoumieu ω (f + g) := by
  rcases hf with ⟨l₁, C₁, hf⟩; rcases hg with ⟨l₂, C₂, hg⟩
  exact ⟨max l₁ l₂, C₁ + C₂,
    (hf.mono_lam hω (le_max_left _ _)).add (hg.mono_lam hω (le_max_right _ _))⟩

theorem IsPeriodicRoumieu.neg {ω : ℝ → ℝ} {n : ℕ} {f : PeriodicTorus n → ℂ}
    (hf : IsPeriodicRoumieu ω f) : IsPeriodicRoumieu ω (-f) := by
  rcases hf with ⟨lam, C, hf⟩; exact ⟨lam, C, hf.neg⟩

theorem IsPeriodicRoumieu.sub {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {n : ℕ}
    {f g : PeriodicTorus n → ℂ} (hf : IsPeriodicRoumieu ω f) (hg : IsPeriodicRoumieu ω g) :
    IsPeriodicRoumieu ω (f - g) := by simpa only [sub_eq_add_neg] using hf.add hω hg.neg

theorem IsPeriodicRoumieu.smul {ω : ℝ → ℝ} {n : ℕ} {f : PeriodicTorus n → ℂ} (c : ℂ)
    (hf : IsPeriodicRoumieu ω f) : IsPeriodicRoumieu ω (c • f) := by
  rcases hf with ⟨lam, C, hf⟩; exact ⟨lam, ‖c‖ * C, hf.smul c⟩

theorem HasRoumieuBound.mul {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {n : ℕ} {lam C₁ C₂ : ℝ}
    {f g : PeriodicTorus n → ℂ} (hf : HasRoumieuBound ω lam f C₁)
    (hg : HasRoumieuBound ω lam g C₂) :
    ∃ C' > (0 : ℝ), ∃ lam' > lam, HasRoumieuBound ω lam' (f * g) C' := by
  have hC₁ := hf.2.2.1; have hC₂ := hg.2.2.1
  obtain ⟨K, hK0, lam', hlam', hK⟩ := exists_const_mul_exp_youngConjugate_le hω
    (by norm_num : (0 : ℝ) < 2) hf.1
  refine ⟨(C₁ * C₂ + 1) * K, by positivity, lam', hlam',
    hf.1.trans hlam', hf.2.1.mul hg.2.1, by positivity, fun α x ↦ ?_⟩
  rw [bmtMatrixSeq_eq_exp_youngConjugate]
  change ‖partialDerivVec ℝ α (torusLift f * torusLift g) x‖ ≤ _
  rw [partialDerivVec_mul_complex α (hf.2.1.contDiffAt.of_le (by simp))
    (hg.2.1.contDiffAt.of_le (by simp))]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ β ∈ MultiIndex.iicFinset α,
      ‖(α.choose β : ℂ) * partialDerivVec ℝ β (torusLift f) x *
        partialDerivVec ℝ (α - β) (torusLift g) x‖ ≤
        (α.choose β : ℝ) * (C₁ * C₂ * Real.exp (lam⁻¹ * youngConjugate ω (α.degree * lam))) := by
    intro β hβ; have hβle := MultiIndex.mem_iicFinset_iff.1 hβ
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    have hsuper := superadditive_youngConjugate hω
      (mul_nonneg (Nat.cast_nonneg β.degree) hf.1.le)
      (mul_nonneg (Nat.cast_nonneg (α - β).degree) hf.1.le)
    have hdeg_add : (β.degree : ℝ) * lam + ((α - β).degree : ℝ) * lam = (α.degree : ℝ) * lam := by
      rw [← add_mul]; congr 1; rw [MultiIndex.degree_sub hβle]
      exact_mod_cast Nat.add_sub_of_le (Finset.sum_le_sum fun i _ ↦ hβle i)
    rw [hdeg_add] at hsuper
    have hexp_mul : Real.exp (lam⁻¹ * youngConjugate ω (β.degree * lam)) *
        Real.exp (lam⁻¹ * youngConjugate ω ((α - β).degree * lam)) ≤
        Real.exp (lam⁻¹ * youngConjugate ω (α.degree * lam)) := by
      rw [← Real.exp_add, ← mul_add]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsuper (inv_pos.mpr hf.1).le)
    calc (α.choose β : ℝ) * ‖partialDerivVec ℝ β (torusLift f) x‖ *
          ‖partialDerivVec ℝ (α - β) (torusLift g) x‖
        ≤ (α.choose β : ℝ) * (C₁ * Real.exp (lam⁻¹ * youngConjugate ω (β.degree * lam))) *
            (C₂ * Real.exp (lam⁻¹ * youngConjugate ω ((α - β).degree * lam))) := by
          gcongr
          · simpa only [bmtMatrixSeq_eq_exp_youngConjugate] using hf.2.2.2 β x
          · simpa only [bmtMatrixSeq_eq_exp_youngConjugate] using hg.2.2.2 (α - β) x
      _ = (α.choose β : ℝ) * (C₁ * C₂ * (Real.exp (lam⁻¹ * youngConjugate ω (β.degree * lam)) *
            Real.exp (lam⁻¹ * youngConjugate ω ((α - β).degree * lam)))) := by ring
      _ ≤ (α.choose β : ℝ) * (C₁ * C₂ * Real.exp (lam⁻¹ * youngConjugate ω (α.degree * lam))) := by
          gcongr
  have hsum_choose : ∑ β ∈ MultiIndex.iicFinset α, (α.choose β : ℝ) = (2 : ℝ) ^ α.degree := by
    have h1 : ∑ β ∈ MultiIndex.iicFinset α, α.choose β = 2 ^ α.degree := by
      rw [← Nat.sum_range_choose α.degree]
      trans ∑ j ∈ Finset.range (α.degree + 1),
        ∑ β ∈ (MultiIndex.iicFinset α).filter (fun β ↦ β.degree = j), α.choose β
      · rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext β; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
          exact ⟨fun hβ ↦ ⟨β.degree, Nat.lt_succ_of_le (Finset.sum_le_sum fun i _ ↦
            MultiIndex.mem_iicFinset_iff.1 hβ i), hβ, rfl⟩, fun ⟨_, _, hβ, _⟩ ↦ hβ⟩
        · intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro β hbi hbj
          exact absurd ((Finset.mem_filter.1 hbi).2.symm.trans (Finset.mem_filter.1 hbj).2) hij
      · exact Finset.sum_congr rfl fun j _ ↦ sum_multiIndex_choose_of_degree_eq α j
    exact_mod_cast h1
  calc ∑ β ∈ MultiIndex.iicFinset α, ‖(α.choose β : ℂ) * partialDerivVec ℝ β (torusLift f) x *
        partialDerivVec ℝ (α - β) (torusLift g) x‖
      ≤ (∑ β ∈ MultiIndex.iicFinset α, (α.choose β : ℝ)) *
          (C₁ * C₂ * Real.exp (lam⁻¹ * youngConjugate ω (α.degree * lam))) :=
        (Finset.sum_le_sum hterm).trans_eq (Finset.sum_mul _ _ _).symm
    _ = (C₁ * C₂) *
          ((2 : ℝ) ^ α.degree * Real.exp (lam⁻¹ * youngConjugate ω (α.degree * lam))) := by
        rw [hsum_choose]; ring
    _ ≤ (C₁ * C₂ + 1) * (K * Real.exp (lam'⁻¹ * youngConjugate ω (α.degree * lam'))) :=
        mul_le_mul (by linarith) (hK α.degree) (by positivity)
          (add_nonneg (mul_nonneg hC₁ hC₂) one_pos.le)
    _ = ((C₁ * C₂ + 1) * K) * Real.exp (lam'⁻¹ * youngConjugate ω (α.degree * lam')) := by ring

theorem IsPeriodicRoumieu.mul {ω : ℝ → ℝ} (hω : IsBMTWeight ω) {n : ℕ}
    {f g : PeriodicTorus n → ℂ} (hf : IsPeriodicRoumieu ω f) (hg : IsPeriodicRoumieu ω g) :
    IsPeriodicRoumieu ω (f * g) := by
  rcases hf with ⟨l₁, C₁, hf⟩; rcases hg with ⟨l₂, C₂, hg⟩
  obtain ⟨C', _, lam', _, hmul⟩ := (hf.mono_lam hω (le_max_left _ _)).mul hω
    (hg.mono_lam hω (le_max_right _ _))
  exact ⟨lam', C', hmul⟩

/-- The Silva space $\mathcal{E}_{\{\omega\}}(\mathbb{T}^n)$ of periodic Roumieu
ultradifferentiable functions on `PeriodicTorus n`. -/
def PeriodicRoumieu (ω : ℝ → ℝ) (n : ℕ) : Type :=
  {f : PeriodicTorus n → ℂ // IsPeriodicRoumieu ω f}

namespace PeriodicRoumieu
variable {ω : ℝ → ℝ} {n : ℕ}
instance : CoeFun (PeriodicRoumieu ω n) (fun _ ↦ PeriodicTorus n → ℂ) := ⟨Subtype.val⟩

@[ext] theorem ext {f g : PeriodicRoumieu ω n} (h : (f : PeriodicTorus n → ℂ) = g) : f = g :=
  Subtype.ext h

instance : Zero (PeriodicRoumieu ω n) := ⟨⟨0, isPeriodicRoumieu_zero ω⟩⟩

instance : Inhabited (PeriodicRoumieu ω n) := ⟨0⟩

instance : Neg (PeriodicRoumieu ω n) := ⟨fun f ↦ ⟨-f.1, f.2.neg⟩⟩

instance : SMul ℂ (PeriodicRoumieu ω n) := ⟨fun c f ↦ ⟨c • f.1, f.2.smul c⟩⟩

instance : SMul ℝ (PeriodicRoumieu ω n) := ⟨fun r f ↦ (r : ℂ) • f⟩
section AlgebraAndTopology
variable [hω : Fact (IsBMTWeight ω)]
instance : One (PeriodicRoumieu ω n) := ⟨⟨1, isPeriodicRoumieu_one hω.out⟩⟩

instance : Add (PeriodicRoumieu ω n) := ⟨fun f g ↦ ⟨f.1 + g.1, f.2.add hω.out g.2⟩⟩

instance : Sub (PeriodicRoumieu ω n) := ⟨fun f g ↦ ⟨f.1 - g.1, f.2.sub hω.out g.2⟩⟩

instance : Mul (PeriodicRoumieu ω n) := ⟨fun f g ↦ ⟨f.1 * g.1, f.2.mul hω.out g.2⟩⟩

instance : AddCommGroup (PeriodicRoumieu ω n) where
  add_assoc a b c := ext (add_assoc a.1 b.1 c.1); zero_add a := ext (zero_add a.1)
  add_zero a := ext (add_zero a.1); nsmul := nsmulRec; zsmul := zsmulRec
  neg_add_cancel a := ext (neg_add_cancel a.1); add_comm a b := ext (add_comm a.1 b.1)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.1 b.1)

instance : Module ℂ (PeriodicRoumieu ω n) where
  one_smul a := ext (one_smul ℂ a.1); mul_smul c d a := ext (mul_smul c d a.1)
  smul_zero c := ext (smul_zero c); smul_add c a b := ext (smul_add c a.1 b.1)
  add_smul c d a := ext (add_smul c d a.1); zero_smul a := ext (zero_smul ℂ a.1)

instance : Module ℝ (PeriodicRoumieu ω n) where
  one_smul a := ext (by change ((1 : ℝ) : ℂ) • a.1 = a.1; simp)
  mul_smul r s a := ext (by
    change ((r * s : ℝ) : ℂ) • a.1 = (r : ℂ) • ((s : ℂ) • a.1); simp [mul_smul])
  smul_zero r := ext (by change (r : ℂ) • (0 : PeriodicTorus n → ℂ) = 0; simp)
  smul_add r a b := ext (by
    change (r : ℂ) • (a.1 + b.1) = (r : ℂ) • a.1 + (r : ℂ) • b.1; simp [smul_add])
  add_smul r s a := ext (by
    change ((r + s : ℝ) : ℂ) • a.1 = (r : ℂ) • a.1 + (s : ℂ) • a.1; simp [add_smul])
  zero_smul a := ext (by change ((0 : ℝ) : ℂ) • a.1 = 0; simp)

instance : IsScalarTower ℝ ℂ (PeriodicRoumieu ω n) :=
  ⟨fun r c a ↦ ext (by change ((r • c : ℂ) • a.1) = (r : ℂ) • (c • a.1); simp [mul_smul])⟩

instance : CommRing (PeriodicRoumieu ω n) where
  mul_assoc a b c := ext (mul_assoc a.1 b.1 c.1); one_mul a := ext (one_mul a.1)
  mul_one a := ext (mul_one a.1); left_distrib a b c := ext (left_distrib a.1 b.1 c.1)
  right_distrib a b c := ext (right_distrib a.1 b.1 c.1); zero_mul a := ext (zero_mul a.1)
  mul_zero a := ext (mul_zero a.1); mul_comm a b := ext (mul_comm a.1 b.1)
  natCast m := (m : ℂ) • 1
  natCast_zero := ext (by change ((0 : ℕ) : ℂ) • (1 : PeriodicTorus n → ℂ) = 0; simp)
  natCast_succ m := ext (by
    change ((m + 1 : ℕ) : ℂ) • (1 : PeriodicTorus n → ℂ) =
      ((m : ℂ) • (1 : PeriodicTorus n → ℂ)) + 1; simp [add_smul])
  intCast m := (m : ℂ) • 1; intCast_ofNat _ := rfl
  intCast_negSucc m := ext (by
    change ((Int.negSucc m : ℤ) : ℂ) • (1 : PeriodicTorus n → ℂ) =
      -(((m + 1 : ℕ) : ℂ) • (1 : PeriodicTorus n → ℂ))
    rw [Int.cast_negSucc, neg_smul, Nat.cast_add, Nat.cast_one])

instance : Algebra ℂ (PeriodicRoumieu ω n) :=
  Algebra.ofModule
    (fun c a b ↦ ext (by change (c • a.1) * b.1 = c • (a.1 * b.1); exact smul_mul_assoc c a.1 b.1))
    (fun c a b ↦ ext (by change a.1 * (c • b.1) = c • (a.1 * b.1); exact mul_smul_comm c a.1 b.1))

/-- Canonical linear inclusion from `RoumieuBanach ω n k` into `PeriodicRoumieu ω n`. -/
def roumieuIncl (k : ℕ) : RoumieuBanach ω n k →ₗ[ℂ] PeriodicRoumieu ω n where
  toFun f := ⟨f.1, let ⟨C, hf⟩ := f.2; ⟨k + 1, C, hf⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Inductive-limit locally convex topology on `PeriodicRoumieu ω n`. -/
@[instance_reducible]
noncomputable instance instTopologicalSpace : TopologicalSpace (PeriodicRoumieu ω n) :=
  TauCeti.finalLocallyConvexTopology
    (fun k : ℕ ↦ (roumieuIncl (ω := ω) (n := n) k).restrictScalars ℝ)

noncomputable instance instIsTopologicalAddGroup : IsTopologicalAddGroup (PeriodicRoumieu ω n) := by
  unfold instTopologicalSpace; infer_instance

noncomputable instance instContinuousSMulReal : ContinuousSMul ℝ (PeriodicRoumieu ω n) := by
  unfold instTopologicalSpace; infer_instance

noncomputable instance instLocallyConvexSpace : LocallyConvexSpace ℝ (PeriodicRoumieu ω n) := by
  unfold instTopologicalSpace; infer_instance

noncomputable instance instContinuousSMulComplex : ContinuousSMul ℂ (PeriodicRoumieu ω n) := by
  have hI_cont : Continuous (fun f : PeriodicRoumieu ω n ↦ Complex.I • f) := by
    let g : PeriodicRoumieu ω n →ₗ[ℝ] PeriodicRoumieu ω n :=
      (Complex.I • LinearMap.id (R := ℂ) (M := PeriodicRoumieu ω n)).restrictScalars ℝ
    change Continuous g; rw [TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp]
    intro k
    have hcomp : (g ∘ ⇑((roumieuIncl (ω := ω) (n := n) k).restrictScalars ℝ)) =
        fun x ↦ roumieuIncl (ω := ω) (n := n) k (Complex.I • x) :=
      funext fun x ↦ by ext z; simp [g, roumieuIncl]
    rw [hcomp]
    exact (TauCeti.FinalLocallyConvexTopology.continuous
      (fun j ↦ (roumieuIncl (ω := ω) (n := n) j).restrictScalars ℝ) k).comp
      (continuous_const_smul Complex.I)
  refine ⟨?_⟩
  have hfun : (fun p : ℂ × PeriodicRoumieu ω n ↦ p.1 • p.2) =
      fun p ↦ p.1.re • p.2 + p.1.im • (Complex.I • p.2) := by
    ext ⟨c, f⟩ z; change c * f.1 z = (c.re : ℂ) * f.1 z + (c.im : ℂ) * (Complex.I * f.1 z)
    conv_lhs => rw [← Complex.re_add_im c]
    ring
  rw [hfun]
  exact ((Complex.continuous_re.comp continuous_fst).smul continuous_snd).add
    ((Complex.continuous_im.comp continuous_fst).smul (hI_cont.comp continuous_snd))

/-- Continuous linear inclusion `RoumieuBanach ω n k →L[ℂ] PeriodicRoumieu ω n`. -/
noncomputable def inclCLM (k : ℕ) : RoumieuBanach ω n k →L[ℂ] PeriodicRoumieu ω n :=
  { roumieuIncl (ω := ω) (n := n) k with
    cont := TauCeti.FinalLocallyConvexTopology.continuous
      (fun j ↦ (roumieuIncl (ω := ω) (n := n) j).restrictScalars ℝ) k }

@[simp]
theorem inclCLM_apply (k : ℕ) (f : RoumieuBanach ω n k) :
    (inclCLM (ω := ω) (n := n) k f : PeriodicTorus n → ℂ) = f.1 := rfl

/-- Point-evaluation continuous linear functional on `PeriodicRoumieu ω n`. -/
noncomputable def evalCLM (z : PeriodicTorus n) : StrongDual ℂ (PeriodicRoumieu ω n) :=
  TauCeti.FinalLocallyConvexTopology.lift
    (fun j ↦ (roumieuIncl (ω := ω) (n := n) j).restrictScalars ℝ)
    { toFun := fun f ↦ f.1 z, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (fun k ↦ by
      let L : RoumieuBanach ω n k →ₗ[ℂ] ℂ :=
        { toFun := fun f ↦ f.1 z, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      exact (L.mkContinuous 1 fun f ↦ by
        simpa [L, roumieuIncl] using RoumieuBanach.norm_apply_le hω.out f z).continuous)

@[simp]
theorem evalCLM_apply (z : PeriodicTorus n) (f : PeriodicRoumieu ω n) :
    evalCLM z f = f.1 z :=
  TauCeti.FinalLocallyConvexTopology.lift_apply
    (fun j ↦ (roumieuIncl (ω := ω) (n := n) j).restrictScalars ℝ) _ _ f

noncomputable instance instSeparatingDual : SeparatingDual ℂ (PeriodicRoumieu ω n) := by
  refine ⟨fun f hf ↦ ?_⟩
  have hne : ∃ z : PeriodicTorus n, f.1 z ≠ 0 := by by_contra! h; exact hf (ext (funext h))
  obtain ⟨z, hz⟩ := hne
  exact ⟨evalCLM z, by simpa [evalCLM_apply] using hz⟩

noncomputable instance instT2Space : T2Space (PeriodicRoumieu ω n) :=
  SeparatingDual.t2Space (R := ℂ)

theorem inclCLM_comp (k : ℕ) :
    (inclCLM (ω := ω) (n := n) (k + 1)).comp (roumieuStepMap hω.out n k) =
      inclCLM (ω := ω) (n := n) k :=
  ContinuousLinearMap.ext fun _ ↦ ext (by simp)

theorem inclCLM_injective (k : ℕ) :
    Function.Injective (inclCLM (ω := ω) (n := n) k) := fun _ _ h ↦ by
  apply RoumieuBanach.ext
  simpa [inclCLM_apply] using
    congrArg (fun g : PeriodicRoumieu ω n ↦ (g : PeriodicTorus n → ℂ)) h

theorem inclCLM_cover (f : PeriodicRoumieu ω n) :
    ∃ k y, inclCLM (ω := ω) (n := n) k y = f := by
  obtain ⟨k, C, hC⟩ := (isPeriodicRoumieu_iff_exists_nat hω.out).1 f.2
  exact ⟨k, ⟨f.1, C, hC⟩, ext rfl⟩

theorem final_continuous (ψ : PeriodicRoumieu ω n →ₗ[ℂ] ℂ)
    (hψ : ∀ k, Continuous (ψ ∘ inclCLM (ω := ω) (n := n) k)) : Continuous ψ :=
  (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
    (fun j ↦ (roumieuIncl (ω := ω) (n := n) j).restrictScalars ℝ) ψ).2 fun k ↦ by
      simpa only [show ⇑((roumieuIncl (ω := ω) (n := n) k).restrictScalars ℝ) =
        ⇑(inclCLM (ω := ω) (n := n) k) from rfl] using hψ k

end AlgebraAndTopology

end PeriodicRoumieu

/-- Bounded-set regularity in `PeriodicRoumieu ω n`. -/
theorem isVonNBounded_periodicRoumieu_iff {ω : ℝ → ℝ} [hω : Fact (IsBMTWeight ω)] {n : ℕ}
    {S : Set (PeriodicRoumieu ω n)} :
    Bornology.IsVonNBounded ℂ S ↔
      ∃ k : ℕ, ∃ R : ℝ, S ⊆ PeriodicRoumieu.inclCLM (ω := ω) (n := n) k '' Metric.closedBall 0 R :=
  TauCeti.isVonNBounded_iff_exists_subset_image_closedBall
    (T := roumieuStepMap hω.out n) (ι := PeriodicRoumieu.inclCLM (ω := ω) (n := n))
    (fun k ↦ (isCompactOperator_roumieuStepMap hω.out n k).isWeaklyCompact)
    PeriodicRoumieu.inclCLM_comp PeriodicRoumieu.inclCLM_injective
    PeriodicRoumieu.inclCLM_cover PeriodicRoumieu.final_continuous

/-- Canonical topological linear isomorphism between `StrongDual ℂ (PeriodicRoumieu ω n)` and the
projective limit of the duals of `RoumieuBanach ω n k`. -/
noncomputable def periodicRoumieuStrongDualEquiv {ω : ℝ → ℝ} [hω : Fact (IsBMTWeight ω)]
    (n : ℕ) :
    StrongDual ℂ (PeriodicRoumieu ω n) ≃L[ℂ]
      TauCeti.dualProjectiveLimit (roumieuStepMap hω.out n) :=
  TauCeti.dualProjectiveLimit.strongDualEquiv
    (T := roumieuStepMap hω.out n) (ι := PeriodicRoumieu.inclCLM (ω := ω) (n := n))
    (fun k ↦ (isCompactOperator_roumieuStepMap hω.out n k).isWeaklyCompact)
    PeriodicRoumieu.inclCLM_comp PeriodicRoumieu.inclCLM_injective
    PeriodicRoumieu.inclCLM_cover PeriodicRoumieu.final_continuous

end SilvaSpace

end

end Ultradifferentiable
