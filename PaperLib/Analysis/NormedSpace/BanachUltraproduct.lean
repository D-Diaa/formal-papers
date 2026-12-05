module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Ultrafilter.Basic

import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Compactness.Compact

/-!
# Ultraproducts of Normed and Banach Spaces

Constructs the ultraproduct `(X_i)_𝒰` (`NormedSpace.BanachUltraproduct 𝒰 X`) of normed additive
commutative groups `X : I → Type v` along an ultrafilter `𝒰 : Ultrafilter I`, following
Heinrich (1980) and Diestel–Jarchow–Tonge (1995). Because the quotient carrier does not fix a
scalar field, it carries `NormedSpace ℝ` and `NormedSpace 𝕜` (with `SMulCommClass` and
`IsScalarTower`) simultaneously whenever each factor `X i` does.

## Main declarations

* `nullSubgroup`, `BanachUltraproduct`: closed null subgroup and normed ultraproduct carrier.
* `mk`, `mkCLM`, `mkOfBounded`, `rep`: quotient projection, bounded constructor, representative.
* `tendsto_norm`, `mk_eq_iff`, `norm_mk_eq_of_tendsto`, `tendsto_rpow_sum_norm`,
  `tendsto_norm_finset_sum`: exact ultralimit norm `lim_{i → 𝒰} ‖x i‖ = ‖mk 𝒰 x‖`.
* `mapCLM`, `norm_mapCLM_le`, `mapCLM_id`, `mapCLM_comp`, `isometry_mapCLM`: maps on
  ultraproducts of uniformly bounded continuous linear operators.
* `const`, `constLinearIsometry`, `ultrapowerRealEquiv`: diagonal linear isometry and real
  ultrapower isomorphism `ℝ ≃ₗᵢ[ℝ] BanachUltraproduct 𝒰 (fun _ ↦ ℝ)` under standard Lean axioms.
-/

public section
noncomputable section

open Filter Set Topology
open scoped ENNReal

universe u v w

namespace NormedSpace

/-! ### Closed null subgroup and normed ultraproduct carrier -/

private theorem exists_tendsto_Icc {I : Type u} (𝒰 : Ultrafilter I) {f : I → ℝ} {a b : ℝ}
    (hf : ∀ i, f i ∈ Set.Icc a b) : ∃ r ∈ Set.Icc a b, Tendsto f (𝒰 : Filter I) (𝓝 r) :=
  isCompact_Icc.ultrafilter_le_nhds' (𝒰.map f)
    (Filter.mem_map.2 (Filter.Eventually.of_forall hf))

private theorem exists_tendsto_norm_lp {I : Type u} (𝒰 : Ultrafilter I) {X : I → Type v}
    [∀ i, NormedAddCommGroup (X i)] (x : lp X ∞) :
    ∃ r ∈ Set.Icc (0 : ℝ) ‖x‖, Tendsto (fun i ↦ ‖x i‖) (𝒰 : Filter I) (𝓝 r) :=
  exists_tendsto_Icc 𝒰 fun i ↦
    ⟨norm_nonneg (x i), lp.norm_apply_le_norm ENNReal.top_ne_zero x i⟩

/-- The closed null additive subgroup `{x : lp X ∞ | lim_{i → 𝒰} ‖x i‖ = 0}` of `lp X ∞`. -/
def nullSubgroup {I : Type u} (𝒰 : Ultrafilter I) (X : I → Type v)
    [∀ i, NormedAddCommGroup (X i)] : AddSubgroup (lp X ∞) where
  carrier := {x | Tendsto (fun i ↦ ‖x i‖) (𝒰 : Filter I) (𝓝 0)}
  zero_mem' := by simp
  add_mem' {x y} hx hy := squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun i ↦ norm_add_le (x i) (y i)) (by simpa using hx.add hy)
  neg_mem' {x} hx := by
    simpa only [Set.mem_ofPred_eq, lp.coeFn_neg, Pi.neg_apply, norm_neg] using hx

@[simp] theorem mem_nullSubgroup_iff {I : Type u} {𝒰 : Ultrafilter I} {X : I → Type v}
    [∀ i, NormedAddCommGroup (X i)] {x : lp X ∞} :
    x ∈ nullSubgroup 𝒰 X ↔ Tendsto (fun i ↦ ‖x i‖) (𝒰 : Filter I) (𝓝 0) := Iff.rfl

/-- Closedness of `nullSubgroup 𝒰 X` in `lp X ∞`. -/
instance instIsClosedNullSubgroup {I : Type u} (𝒰 : Ultrafilter I) (X : I → Type v)
    [∀ i, NormedAddCommGroup (X i)] : IsClosed (nullSubgroup 𝒰 X : Set (lp X ∞)) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]; intro x hx
  obtain ⟨r, hr_mem, htend⟩ := exists_tendsto_norm_lp 𝒰 x
  have hr : 0 < r := lt_of_le_of_ne hr_mem.1 fun h ↦ hx (mem_nullSubgroup_iff.2 (h ▸ htend))
  refine ⟨r / 2, half_pos hr, fun y hy hy_mem ↦ 𝒰.neBot.ne (eventually_false_iff_eq_bot.mp ?_)⟩
  have hyx : ‖y - x‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
  have hy_tend : Tendsto (fun i ↦ ‖y i‖) (𝒰 : Filter I) (𝓝 0) := hy_mem
  filter_upwards [htend.eventually (Ioi_mem_nhds (by linarith : 3 * r / 4 < r)),
    hy_tend.eventually (Iio_mem_nhds (by linarith : 0 < r / 4))] with i hxi hyi
  have hdiff : ‖x i‖ - ‖y i‖ ≤ ‖y - x‖ := (norm_sub_norm_le (x i) (y i)).trans
    (by simpa [norm_sub_rev] using lp.norm_apply_le_norm ENNReal.top_ne_zero (y - x) i)
  linarith

/-- The **Banach ultraproduct** `(X_i)_𝒰` of normed additive commutative groups along `𝒰`,
realized as `lp X ∞ ⧸ nullSubgroup 𝒰 X`. -/
@[expose] def BanachUltraproduct {I : Type u} (𝒰 : Ultrafilter I) (X : I → Type v)
    [∀ i, NormedAddCommGroup (X i)] : Type (max u v) := lp X ∞ ⧸ nullSubgroup 𝒰 X

namespace BanachUltraproduct
section NormedGroup
variable {I : Type u} {𝒰 : Ultrafilter I} {X : I → Type v} [∀ i, NormedAddCommGroup (X i)]

/-- Normed additive commutative group structure on `BanachUltraproduct 𝒰 X`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (BanachUltraproduct 𝒰 X) :=
  inferInstanceAs <| NormedAddCommGroup (lp X ∞ ⧸ nullSubgroup 𝒰 X)

/-- Completeness of `BanachUltraproduct 𝒰 X` whenever every factor `X i` is complete. -/
instance instCompleteSpace [∀ i, CompleteSpace (X i)] :
    CompleteSpace (BanachUltraproduct 𝒰 X) :=
  QuotientAddGroup.completeSpace_left (lp X ∞) (nullSubgroup 𝒰 X)

/-! ### Quotient projection and bounded-family representatives -/
variable (𝒰) in
/-- Additive quotient projection `lp X ∞ →+ BanachUltraproduct 𝒰 X`. -/
def mk : lp X ∞ →+ BanachUltraproduct 𝒰 X := QuotientAddGroup.mk' (nullSubgroup 𝒰 X)

/-- Surjectivity of the quotient projection `mk 𝒰`. -/
theorem mk_surjective : Function.Surjective (mk 𝒰 (X := X)) := QuotientAddGroup.mk_surjective

/-- Induction principle on `BanachUltraproduct 𝒰 X` along `lp X ∞` representatives. -/
@[elab_as_elim]
theorem induction_on {p : BanachUltraproduct 𝒰 X → Prop} (z : BanachUltraproduct 𝒰 X)
    (h : ∀ x : lp X ∞, p (mk 𝒰 x)) : p z := Quotient.inductionOn' z h

@[simp] theorem mk_zero : mk 𝒰 (0 : lp X ∞) = 0 := map_zero (mk 𝒰)

theorem mk_add (x y : lp X ∞) : mk 𝒰 (x + y) = mk 𝒰 x + mk 𝒰 y := map_add (mk 𝒰) x y

theorem mk_neg (x : lp X ∞) : mk 𝒰 (-x) = -mk 𝒰 x := map_neg (mk 𝒰) x

theorem mk_sub (x y : lp X ∞) : mk 𝒰 (x - y) = mk 𝒰 x - mk 𝒰 y := map_sub (mk 𝒰) x y

theorem mk_sum {ι : Type*} (s : Finset ι) (f : ι → lp X ∞) :
    mk 𝒰 (∑ k ∈ s, f k) = ∑ k ∈ s, mk 𝒰 (f k) := map_sum (mk 𝒰) f s

variable (𝒰) in
/-- Construct an element of `BanachUltraproduct 𝒰 X` from `x : ∀ i, X i` with `Memℓp x ∞`. -/
def mkOfBounded (x : ∀ i, X i) (hx : Memℓp x ∞) : BanachUltraproduct 𝒰 X := mk 𝒰 ⟨x, hx⟩

theorem mkOfBounded_def (x : ∀ i, X i) (hx : Memℓp x ∞) :
    mkOfBounded 𝒰 x hx = mk 𝒰 ⟨x, hx⟩ := by rfl

@[simp] theorem mkOfBounded_coe (x : lp X ∞) : mkOfBounded 𝒰 (⇑x) x.2 = mk 𝒰 x := by rfl

@[simp] theorem mkOfBounded_zero (h0 : Memℓp (0 : ∀ i, X i) ∞ := zero_memℓp) :
    mkOfBounded 𝒰 (0 : ∀ i, X i) h0 = 0 := mk_zero

theorem mkOfBounded_add {x y : ∀ i, X i} (hx : Memℓp x ∞) (hy : Memℓp y ∞)
    (hxy : Memℓp (x + y) ∞ := hx.add hy) :
    mkOfBounded 𝒰 (x + y) hxy = mkOfBounded 𝒰 x hx + mkOfBounded 𝒰 y hy :=
  mk_add ⟨x, hx⟩ ⟨y, hy⟩

theorem mkOfBounded_neg {x : ∀ i, X i} (hx : Memℓp x ∞) (hneg : Memℓp (-x) ∞ := hx.neg) :
    mkOfBounded 𝒰 (-x) hneg = -mkOfBounded 𝒰 x hx := mk_neg ⟨x, hx⟩

theorem mkOfBounded_sub {x y : ∀ i, X i} (hx : Memℓp x ∞) (hy : Memℓp y ∞)
    (hxy : Memℓp (x - y) ∞ := hx.sub hy) :
    mkOfBounded 𝒰 (x - y) hxy = mkOfBounded 𝒰 x hx - mkOfBounded 𝒰 y hy :=
  mk_sub ⟨x, hx⟩ ⟨y, hy⟩

/-- Chosen `lp X ∞` representative of a class `z : BanachUltraproduct 𝒰 X`. -/
def rep (z : BanachUltraproduct 𝒰 X) : lp X ∞ := (mk_surjective z).choose

@[simp] theorem mk_rep (z : BanachUltraproduct 𝒰 X) : mk 𝒰 (rep z) = z :=
  (mk_surjective z).choose_spec

/-! ### Exact ultralimit norm and equality characterizations -/
@[simp] theorem mk_eq_zero_iff {x : lp X ∞} :
    mk 𝒰 x = 0 ↔ Tendsto (fun i ↦ ‖x i‖) (𝒰 : Filter I) (𝓝 0) := QuotientAddGroup.eq_zero_iff x

/-- Two representatives `x, y : lp X ∞` give equal classes iff `‖x i - y i‖ → 0` along `𝒰`. -/
theorem mk_eq_iff {x y : lp X ∞} :
    mk 𝒰 x = mk 𝒰 y ↔ Tendsto (fun i ↦ ‖x i - y i‖) (𝒰 : Filter I) (𝓝 0) := by
  rw [← sub_eq_zero, ← mk_sub, mk_eq_zero_iff]; rfl

/-- Families in `lp X ∞` that agree eventually along `𝒰` have equal classes. -/
theorem mk_eq_of_eventuallyEq {x y : lp X ∞} (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) :
    mk 𝒰 x = mk 𝒰 y :=
  mk_eq_iff.2 <| tendsto_nhds_of_eventually_eq <| h.mono fun _ hi ↦ by simp [hi]

@[simp] theorem mkOfBounded_eq_zero_iff {x : ∀ i, X i} {hx : Memℓp x ∞} :
    mkOfBounded 𝒰 x hx = 0 ↔ Tendsto (fun i ↦ ‖x i‖) (𝒰 : Filter I) (𝓝 0) := mk_eq_zero_iff

/-- Quotient norm contraction `‖mk 𝒰 x‖ ≤ ‖x‖` for every `x : lp X ∞`. -/
theorem norm_mk_le (x : lp X ∞) : ‖mk 𝒰 x‖ ≤ ‖x‖ :=
  QuotientAddGroup.norm_mk_le_norm (S := nullSubgroup 𝒰 X)

/-- **Exact ultralimit norm formula**: coordinate norms `i ↦ ‖x i‖` converge along `𝒰` to
`‖mk 𝒰 x‖` for every `x : lp X ∞`. -/
theorem tendsto_norm (x : lp X ∞) : Tendsto (fun i ↦ ‖x i‖) (𝒰 : Filter I) (𝓝 ‖mk 𝒰 x‖) := by
  obtain ⟨r, hr_mem, htend⟩ := exists_tendsto_norm_lp 𝒰 x
  suffices hnorm : ‖mk 𝒰 x‖ = r by rwa [hnorm]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) ?_
  · classical
    let S : Set I := {i : I | ‖x i‖ < r + ε}
    have hS : S ∈ (𝒰 : Filter I) := htend.eventually (Iio_mem_nhds (by linarith))
    let z : lp X ∞ := ⟨fun i ↦ if i ∈ S then 0 else x i, memℓp_infty ⟨‖x‖, by
      rintro _ ⟨i, rfl⟩
      by_cases hi : i ∈ S <;> simp [hi, lp.norm_apply_le_norm ENNReal.top_ne_zero x i]⟩⟩
    have hr0 : 0 ≤ r := hr_mem.1
    have hbound : ‖x - z‖ ≤ r + ε := lp.norm_le_of_forall_le (by linarith) fun i ↦ by
      change ‖x i - (if i ∈ S then 0 else x i)‖ ≤ r + ε
      by_cases hi : i ∈ S
      · simpa [hi] using (show ‖x i‖ < r + ε from hi).le
      · simp only [hi, ↓reduceIte, sub_self, norm_zero]; linarith
    have hz0 : mk 𝒰 z = 0 := mk_eq_zero_iff.2 <|
      tendsto_nhds_of_eventually_eq (by filter_upwards [hS] with i hi; simp [z, hi])
    have hmk_eq : mk 𝒰 x = mk 𝒰 (x - z) := by rw [mk_sub, hz0, sub_zero]
    exact (congrArg norm hmk_eq).le.trans ((norm_mk_le (x - z)).trans hbound)
  · change r ≤ ‖(QuotientAddGroup.mk x : lp X ∞ ⧸ nullSubgroup 𝒰 X)‖
    rw [QuotientAddGroup.le_norm_iff]; intro y hy
    obtain ⟨s, _, hy_tend⟩ := exists_tendsto_norm_lp 𝒰 y
    have hdiff : Tendsto (fun i ↦ ‖y i‖ - ‖x i‖) (𝒰 : Filter I) (𝓝 0) :=
      squeeze_zero_norm
        (fun i ↦ by simpa only [Real.norm_eq_abs] using abs_norm_sub_norm_le (y i) (x i))
        (mk_eq_iff.1 hy)
    rw [← (tendsto_nhds_unique hy_tend (by simpa using hdiff.add htend) : s = r)]
    exact le_of_tendsto hy_tend
      (Filter.Eventually.of_forall (lp.norm_apply_le_norm ENNReal.top_ne_zero y))

/-- Coordinate norms of `mkOfBounded 𝒰 x hx` converge along `𝒰` to `‖mkOfBounded 𝒰 x hx‖`. -/
theorem tendsto_norm_mkOfBounded (x : ∀ i, X i) (hx : Memℓp x ∞) :
    Tendsto (fun i ↦ ‖x i‖) (𝒰 : Filter I) (𝓝 ‖mkOfBounded 𝒰 x hx‖) := tendsto_norm ⟨x, hx⟩

/-- Coordinate norms of the chosen representative `rep z` converge along `𝒰` to `‖z‖`. -/
theorem tendsto_norm_rep (z : BanachUltraproduct 𝒰 X) :
    Tendsto (fun i ↦ ‖rep z i‖) (𝒰 : Filter I) (𝓝 ‖z‖) := by
  simpa only [mk_rep] using tendsto_norm (𝒰 := 𝒰) (rep z)

/-- Uniqueness of the ultralimit norm: if `‖x i‖ → L` along `𝒰`, then `‖mk 𝒰 x‖ = L`. -/
theorem norm_mk_eq_of_tendsto {x : lp X ∞} {L : ℝ}
    (h : Tendsto (fun i ↦ ‖x i‖) (𝒰 : Filter I) (𝓝 L)) : ‖mk 𝒰 x‖ = L :=
  tendsto_nhds_unique (tendsto_norm x) h

/-- Representation of `‖mk 𝒰 x‖` via `Filter.limUnder` along `𝒰`. -/
theorem norm_mk_eq_limUnder (x : lp X ∞) :
    ‖mk 𝒰 x‖ = (𝒰 : Filter I).limUnder fun i ↦ ‖x i‖ := (tendsto_norm x).limUnder_eq.symm

/-- Eventual upper norm bound along `𝒰` passes to `‖mk 𝒰 x‖`. -/
theorem norm_mk_le_of_eventually {x : lp X ∞} {C : ℝ}
    (h : ∀ᶠ i in (𝒰 : Filter I), ‖x i‖ ≤ C) : ‖mk 𝒰 x‖ ≤ C := le_of_tendsto (tendsto_norm x) h

/-- Eventual lower norm bound along `𝒰` passes to `‖mk 𝒰 x‖`. -/
theorem le_norm_mk_of_eventually {x : lp X ∞} {c : ℝ}
    (h : ∀ᶠ i in (𝒰 : Filter I), c ≤ ‖x i‖) : c ≤ ‖mk 𝒰 x‖ := ge_of_tendsto (tendsto_norm x) h

private theorem tendsto_sum_real {α ι : Type*} {l : Filter α} (s : Finset ι) {f : ι → α → ℝ}
    {g : ι → ℝ} (hf : ∀ k ∈ s, Tendsto (f k) l (𝓝 (g k))) :
    Tendsto (fun a ↦ ∑ k ∈ s, f k a) l (𝓝 (∑ k ∈ s, g k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert k t hk ih =>
    simp_rw [Finset.sum_insert hk]
    exact (hf k (Finset.mem_insert_self k t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Finite `ℓ_p` norm combinations converge along `𝒰` to the ultraproduct `ℓ_p` sum for `p > 0`.
-/
theorem tendsto_rpow_finset_sum_norm {ι : Type*} (s : Finset ι) {p : ℝ} (hp : 0 < p)
    (x : ι → lp X ∞) :
    Tendsto (fun i ↦ (∑ k ∈ s, ‖x k i‖ ^ p) ^ (1 / p)) (𝒰 : Filter I)
      (𝓝 ((∑ k ∈ s, ‖mk 𝒰 (x k)‖ ^ p) ^ (1 / p))) :=
  (tendsto_sum_real s fun k _ ↦
    (tendsto_norm (x k)).rpow_const (Or.inr hp.le)).rpow_const (Or.inr (by positivity))

/-- `Fin N`-indexed `ℓ_p` norm combinations converge along `𝒰` to the ultraproduct `ℓ_p` sum. -/
theorem tendsto_rpow_sum_norm {N : ℕ} {p : ℝ} (hp : 0 < p) (x : Fin N → lp X ∞) :
    Tendsto (fun i ↦ (∑ k : Fin N, ‖x k i‖ ^ p) ^ (1 / p)) (𝒰 : Filter I)
      (𝓝 ((∑ k : Fin N, ‖mk 𝒰 (x k)‖ ^ p) ^ (1 / p))) :=
  tendsto_rpow_finset_sum_norm Finset.univ hp x
end NormedGroup

/-! ### Scalar multiplication and `NormedSpace` structure -/
section NormedSpaceStructure
variable {I : Type u} {𝒰 : Ultrafilter I} {X : I → Type v} [∀ i, NormedAddCommGroup (X i)]

/-- Coordinatewise scalar multiplication instance on `BanachUltraproduct 𝒰 X` over `𝕜`. -/
instance instSMul {𝕜 : Type*} [NormedField 𝕜] [∀ i, NormedSpace 𝕜 (X i)] :
    SMul 𝕜 (BanachUltraproduct 𝒰 X) where
  smul c := Quotient.map' (c • ·) fun x y hxy ↦ by
    rw [QuotientAddGroup.leftRel_apply, ← neg_mem_iff, neg_add_rev, neg_neg, add_comm,
      ← sub_eq_add_neg, mem_nullSubgroup_iff] at hxy ⊢
    have hfun : (fun i ↦ ‖(c • x - c • y) i‖) = fun i ↦ ‖c‖ * ‖(x - y) i‖ := by
      ext i; rw [← smul_sub, lp.coeFn_smul, Pi.smul_apply, norm_smul]
    rw [hfun]; simpa using hxy.const_mul ‖c‖

@[simp] theorem mk_smul {𝕜 : Type*} [NormedField 𝕜] [∀ i, NormedSpace 𝕜 (X i)] (c : 𝕜)
    (x : lp X ∞) : mk 𝒰 (c • x) = c • mk 𝒰 x := by
  change QuotientAddGroup.mk (c • x) = Quotient.map' (c • ·) _ (QuotientAddGroup.mk x); rfl

@[simp] theorem mkOfBounded_smul {𝕜 : Type*} [NormedField 𝕜] [∀ i, NormedSpace 𝕜 (X i)] (c : 𝕜)
    {x : ∀ i, X i} (hx : Memℓp x ∞) (hcx : Memℓp (c • x) ∞ := hx.const_smul c) :
    mkOfBounded 𝒰 (c • x) hcx = c • mkOfBounded 𝒰 x hx := mk_smul c ⟨x, hx⟩

/-- `𝕜`-module structure on `BanachUltraproduct 𝒰 X`. -/
instance instModule {𝕜 : Type*} [NormedField 𝕜] [∀ i, NormedSpace 𝕜 (X i)] :
    Module 𝕜 (BanachUltraproduct 𝒰 X) :=
  Function.Surjective.module 𝕜 (mk 𝒰) (mk_surjective) (mk_smul)

/-- `NormedSpace 𝕜` structure on `BanachUltraproduct 𝒰 X` for any normed field `𝕜`. -/
instance instNormedSpace {𝕜 : Type*} [NormedField 𝕜] [∀ i, NormedSpace 𝕜 (X i)] :
    NormedSpace 𝕜 (BanachUltraproduct 𝒰 X) where
  norm_smul_le c z := induction_on z fun x ↦ by
    rw [← mk_smul]
    exact le_of_tendsto_of_tendsto (tendsto_norm (c • x)) ((tendsto_norm x).const_mul ‖c‖)
      (Filter.Eventually.of_forall fun i ↦ norm_smul_le c (x i))

/-- Commuting scalar actions on the factors `X i` descend to `BanachUltraproduct 𝒰 X`. -/
instance instSMulCommClass {𝕜₁ 𝕜₂ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂]
    [∀ i, NormedSpace 𝕜₁ (X i)] [∀ i, NormedSpace 𝕜₂ (X i)] [∀ i, SMulCommClass 𝕜₁ 𝕜₂ (X i)] :
    SMulCommClass 𝕜₁ 𝕜₂ (BanachUltraproduct 𝒰 X) where
  smul_comm c₁ c₂ z := induction_on z fun x ↦ by
    rw [← mk_smul, ← mk_smul, ← mk_smul, ← mk_smul, smul_comm]

/-- Scalar-tower compatibility (including `IsScalarTower ℝ 𝕜`) descends to `BanachUltraproduct`.
-/
instance instIsScalarTower {𝕜₁ 𝕜₂ : Type*} [NormedField 𝕜₁] [NormedField 𝕜₂] [SMul 𝕜₁ 𝕜₂]
    [∀ i, NormedSpace 𝕜₁ (X i)] [∀ i, NormedSpace 𝕜₂ (X i)] [∀ i, IsScalarTower 𝕜₁ 𝕜₂ (X i)] :
    IsScalarTower 𝕜₁ 𝕜₂ (BanachUltraproduct 𝒰 X) where
  smul_assoc c₁ c₂ z := induction_on z fun x ↦ by
    rw [← mk_smul, ← mk_smul, ← mk_smul, smul_assoc]

private theorem coeFn_lp_finset_sum {ι : Type*} (s : Finset ι) (f : ι → lp X ∞) (i : I) :
    (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih, Finset.sum_insert ha]

/-- Norms of finite linear combinations `i ↦ ‖∑ k ∈ s, c k • x k i‖` converge along `𝒰` to
`‖∑ k ∈ s, c k • mk 𝒰 (x k)‖`. -/
theorem tendsto_norm_finset_sum {ι : Type*} {𝕜 : Type*} [NormedField 𝕜] (s : Finset ι)
    (c : ι → 𝕜) [∀ i, NormedSpace 𝕜 (X i)] (x : ι → lp X ∞) :
    Tendsto (fun i ↦ ‖∑ k ∈ s, c k • x k i‖) (𝒰 : Filter I)
      (𝓝 ‖∑ k ∈ s, c k • mk 𝒰 (x k)‖) := by
  have hsum_mk : mk 𝒰 (∑ k ∈ s, c k • x k) = ∑ k ∈ s, c k • mk 𝒰 (x k) := by
    rw [mk_sum]; exact Finset.sum_congr rfl fun k _ ↦ mk_smul (c k) (x k)
  have hfun : (fun i ↦ ‖∑ k ∈ s, c k • x k i‖) = fun i ↦ ‖(∑ k ∈ s, c k • x k) i‖ := by
    ext i; rw [coeFn_lp_finset_sum]; simp only [lp.coeFn_smul, Pi.smul_apply]
  rw [hfun, ← hsum_mk]; exact tendsto_norm (∑ k ∈ s, c k • x k)
end NormedSpaceStructure

/-- Bundled continuous `𝕜`-linear quotient projection `lp X ∞ →L[𝕜] BanachUltraproduct 𝒰 X`. -/
def mkCLM (𝕜 : Type*) [NormedField 𝕜] {I : Type u} (𝒰 : Ultrafilter I) (X : I → Type v)
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)] :
    lp X ∞ →L[𝕜] BanachUltraproduct 𝒰 X :=
  LinearMap.mkContinuous { toFun := mk 𝒰, map_add' := mk_add, map_smul' := mk_smul }
    1 (fun x ↦ by rw [one_mul]; exact norm_mk_le x)

@[simp] theorem mkCLM_apply (𝕜 : Type*) [NormedField 𝕜] {I : Type u} (𝒰 : Ultrafilter I)
    (X : I → Type v) [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)] (x : lp X ∞) :
    mkCLM 𝕜 𝒰 X x = mk 𝒰 x := by
  let f : lp X ∞ →ₗ[𝕜] BanachUltraproduct 𝒰 X :=
    { toFun := mk 𝒰, map_add' := mk_add, map_smul' := mk_smul }
  change f.mkContinuous 1 _ x = mk 𝒰 x; exact LinearMap.mkContinuous_apply f 1 _ x

/-- The quotient projection `mkCLM 𝕜 𝒰 X` is a contraction (`‖mkCLM 𝕜 𝒰 X‖ ≤ 1`). -/
theorem norm_mkCLM_le (𝕜 : Type*) [NontriviallyNormedField 𝕜] {I : Type u} (𝒰 : Ultrafilter I)
    (X : I → Type v) [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)] :
    ‖mkCLM 𝕜 𝒰 X‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, mkCLM_apply]; exact norm_mk_le x

/-! ### Ultraproducts of uniformly bounded families of continuous linear maps -/
section MapCLM
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {I : Type u} {X : I → Type v} {Y : I → Type w}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]
  [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]

/-- Coordinatewise application of a uniformly norm-bounded family preserves `Memℓp · ∞`. -/
theorem memℓp_map_of_memℓp {T : ∀ i, X i →L[𝕜] Y i}
    (hT : BddAbove (Set.range fun i ↦ ‖T i‖)) {x : ∀ i, X i} (hx : Memℓp x ∞) :
    Memℓp (fun i ↦ T i (x i)) ∞ := by
  obtain ⟨M, hM⟩ := hT; obtain ⟨C, hC⟩ := memℓp_infty_iff.1 hx
  refine memℓp_infty ⟨max M 0 * max C 0, ?_⟩; rintro _ ⟨i, rfl⟩
  exact (T i).le_opNorm (x i) |>.trans (mul_le_mul ((hM ⟨i, rfl⟩).trans (le_max_left M 0))
    ((hC ⟨i, rfl⟩).trans (le_max_left C 0)) (norm_nonneg _) (le_max_right M 0))

/-- Coordinatewise image of `x : lp X ∞` under a uniformly bounded family lies in `Memℓp`. -/
theorem memℓp_map {T : ∀ i, X i →L[𝕜] Y i} (hT : BddAbove (Set.range fun i ↦ ‖T i‖))
    (x : lp X ∞) : Memℓp (fun i ↦ T i (x i)) ∞ := memℓp_map_of_memℓp hT x.2

private def mapLinear (𝒰 : Ultrafilter I) (T : ∀ i, X i →L[𝕜] Y i)
    (hT : BddAbove (Set.range fun i ↦ ‖T i‖)) :
    BanachUltraproduct 𝒰 X →ₗ[𝕜] BanachUltraproduct 𝒰 Y :=
  let φ0 : lp X ∞ →+ BanachUltraproduct 𝒰 Y :=
    { toFun := fun x ↦ mkOfBounded 𝒰 (fun i ↦ T i (x i)) (memℓp_map hT x)
      map_zero' := (mkOfBounded_eq_zero_iff).2 <| by
        simpa only [lp.coeFn_zero, Pi.zero_apply, map_zero, norm_zero] using tendsto_const_nhds
      map_add' := fun x₁ x₂ ↦ by
        rw [← mkOfBounded_add]
        exact mk_eq_of_eventuallyEq
          (Filter.Eventually.of_forall fun i ↦ map_add (T i) (x₁ i) (x₂ i)) }
  let φ : lp X ∞ ⧸ nullSubgroup 𝒰 X →+ BanachUltraproduct 𝒰 Y :=
    QuotientAddGroup.lift (nullSubgroup 𝒰 X) φ0 fun x hx ↦ by
      change mkOfBounded 𝒰 _ _ = 0; rw [mkOfBounded_eq_zero_iff]; obtain ⟨M, hM⟩ := hT
      exact squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun i ↦ (T i).le_opNorm (x i) |>.trans
          (mul_le_mul_of_nonneg_right ((hM ⟨i, rfl⟩).trans (le_max_left M 0)) (norm_nonneg _)))
        (by simpa using (mem_nullSubgroup_iff.1 hx).const_mul (max M 0))
  { toFun := φ, map_add' := φ.map_add, map_smul' := fun c z ↦ induction_on z fun x ↦ by
      have hlhs : φ (mk 𝒰 (c • x)) = φ0 (c • x) := rfl
      have hrhs : φ (mk 𝒰 x) = φ0 x := rfl
      rw [← mk_smul, RingHom.id_apply, hlhs, hrhs]
      change mkOfBounded 𝒰 _ _ = c • mkOfBounded 𝒰 _ _; rw [← mkOfBounded_smul]
      exact mk_eq_of_eventuallyEq (Filter.Eventually.of_forall fun i ↦ map_smul (T i) c (x i)) }

private theorem mapLinear_mk (𝒰 : Ultrafilter I) (T : ∀ i, X i →L[𝕜] Y i)
    (hT : BddAbove (Set.range fun i ↦ ‖T i‖)) (x : lp X ∞) :
    mapLinear 𝒰 T hT (mk 𝒰 x) = mkOfBounded 𝒰 (fun i ↦ T i (x i)) (memℓp_map hT x) := rfl

/-- **Ultraproduct `(T_i)_𝒰` of a uniformly bounded family of continuous linear maps**. -/
def mapCLM (𝒰 : Ultrafilter I) (T : ∀ i, X i →L[𝕜] Y i)
    (hT : BddAbove (Set.range fun i ↦ ‖T i‖)) :
    BanachUltraproduct 𝒰 X →L[𝕜] BanachUltraproduct 𝒰 Y :=
  (mapLinear 𝒰 T hT).mkContinuous (⨆ i, ‖T i‖) fun z ↦ induction_on z fun x ↦ by
    rw [mapLinear_mk]
    exact le_of_tendsto_of_tendsto
      (tendsto_norm_mkOfBounded (fun i ↦ T i (x i)) (memℓp_map hT x))
      ((tendsto_norm x).const_mul (⨆ j, ‖T j‖))
      (Filter.Eventually.of_forall fun i ↦ (T i).le_opNorm (x i) |>.trans
        (mul_le_mul_of_nonneg_right (le_ciSup hT i) (norm_nonneg _)))

@[simp] theorem mapCLM_mk (𝒰 : Ultrafilter I) (T : ∀ i, X i →L[𝕜] Y i)
    (hT : BddAbove (Set.range fun i ↦ ‖T i‖)) (x : lp X ∞) :
    mapCLM 𝒰 T hT (mk 𝒰 x) = mkOfBounded 𝒰 (fun i ↦ T i (x i)) (memℓp_map hT x) := by
  change (mapLinear 𝒰 T hT).mkContinuous _ _ (mk 𝒰 x) = _
  rw [LinearMap.mkContinuous_apply, mapLinear_mk]

@[simp] theorem mapCLM_mkOfBounded (𝒰 : Ultrafilter I) (T : ∀ i, X i →L[𝕜] Y i)
    (hT : BddAbove (Set.range fun i ↦ ‖T i‖)) (x : ∀ i, X i) (hx : Memℓp x ∞) :
    mapCLM 𝒰 T hT (mkOfBounded 𝒰 x hx) =
      mkOfBounded 𝒰 (fun i ↦ T i (x i)) (memℓp_map_of_memℓp hT hx) :=
  mapCLM_mk 𝒰 T hT ⟨x, hx⟩

/-- Coordinate norms `i ↦ ‖T i (x i)‖` converge along `𝒰` to `‖mapCLM 𝒰 T hT (mk 𝒰 x)‖`. -/
theorem tendsto_norm_mapCLM_mk (𝒰 : Ultrafilter I) (T : ∀ i, X i →L[𝕜] Y i)
    (hT : BddAbove (Set.range fun i ↦ ‖T i‖)) (x : lp X ∞) :
    Tendsto (fun i ↦ ‖T i (x i)‖) (𝒰 : Filter I) (𝓝 ‖mapCLM 𝒰 T hT (mk 𝒰 x)‖) := by
  rw [mapCLM_mk]; exact tendsto_norm_mkOfBounded _ _

/-- Coordinate norms `i ↦ ‖T i (rep z i)‖` converge along `𝒰` to `‖mapCLM 𝒰 T hT z‖`. -/
theorem tendsto_norm_mapCLM_rep (𝒰 : Ultrafilter I) (T : ∀ i, X i →L[𝕜] Y i)
    (hT : BddAbove (Set.range fun i ↦ ‖T i‖)) (z : BanachUltraproduct 𝒰 X) :
    Tendsto (fun i ↦ ‖T i (rep z i)‖) (𝒰 : Filter I) (𝓝 ‖mapCLM 𝒰 T hT z‖) := by
  simpa only [mk_rep] using tendsto_norm_mapCLM_mk 𝒰 T hT (rep z)

/-- Eventual operator-norm bound `∀ᶠ i in 𝒰, ‖T i‖ ≤ C` passes to `‖mapCLM 𝒰 T hT‖ ≤ C`. -/
theorem norm_mapCLM_le_of_eventually (𝒰 : Ultrafilter I) (T : ∀ i, X i →L[𝕜] Y i)
    (hT : BddAbove (Set.range fun i ↦ ‖T i‖)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ᶠ i in (𝒰 : Filter I), ‖T i‖ ≤ C) : ‖mapCLM 𝒰 T hT‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC0 fun z ↦ induction_on z fun x ↦
    le_of_tendsto_of_tendsto (tendsto_norm_mapCLM_mk 𝒰 T hT x) ((tendsto_norm x).const_mul C)
      (hC.mono fun i hi ↦ (T i).le_opNorm (x i) |>.trans
        (mul_le_mul_of_nonneg_right hi (norm_nonneg _)))

/-- Unconditional operator-norm bound `‖mapCLM 𝒰 T hT‖ ≤ ⨆ i, ‖T i‖`. -/
theorem norm_mapCLM_le (𝒰 : Ultrafilter I) (T : ∀ i, X i →L[𝕜] Y i)
    (hT : BddAbove (Set.range fun i ↦ ‖T i‖)) : ‖mapCLM 𝒰 T hT‖ ≤ ⨆ i, ‖T i‖ := by
  obtain ⟨i₀⟩ : Nonempty I := Filter.nonempty_of_neBot (f := (𝒰 : Filter I))
  exact norm_mapCLM_le_of_eventually 𝒰 T hT ((norm_nonneg (T i₀)).trans (le_ciSup hT i₀))
    (Filter.Eventually.of_forall fun i ↦ le_ciSup hT i)

/-- The ultraproduct of identity operators equals the identity operator on `BanachUltraproduct`.
-/
@[simp] theorem mapCLM_id (𝒰 : Ultrafilter I)
    (hid : BddAbove (Set.range fun i ↦ ‖ContinuousLinearMap.id 𝕜 (X i)‖) :=
      ⟨1, by rintro _ ⟨i, rfl⟩; exact ContinuousLinearMap.norm_id_le⟩) :
    mapCLM 𝒰 (fun i ↦ ContinuousLinearMap.id 𝕜 (X i)) hid =
      ContinuousLinearMap.id 𝕜 (BanachUltraproduct 𝒰 X) := by
  ext z; exact induction_on z fun x ↦ by simp

/-- Functoriality of `mapCLM` under operator composition. -/
theorem mapCLM_comp {Z : I → Type*} [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace 𝕜 (Z i)]
    (𝒰 : Ultrafilter I) (S : ∀ i, Y i →L[𝕜] Z i) (hS : BddAbove (Set.range fun i ↦ ‖S i‖))
    (T : ∀ i, X i →L[𝕜] Y i) (hT : BddAbove (Set.range fun i ↦ ‖T i‖))
    (hST : BddAbove (Set.range fun i ↦ ‖(S i).comp (T i)‖) := by
      obtain ⟨M₁, hM₁⟩ := hS; obtain ⟨M₂, hM₂⟩ := hT
      refine ⟨max M₁ 0 * max M₂ 0, ?_⟩; rintro _ ⟨i, rfl⟩
      exact (ContinuousLinearMap.opNorm_comp_le (S i) (T i)).trans
        (mul_le_mul ((hM₁ ⟨i, rfl⟩).trans (le_max_left M₁ 0))
          ((hM₂ ⟨i, rfl⟩).trans (le_max_left M₂ 0)) (norm_nonneg _) (le_max_right M₁ 0))) :
    (mapCLM 𝒰 S hS).comp (mapCLM 𝒰 T hT) = mapCLM 𝒰 (fun i ↦ (S i).comp (T i)) hST := by
  ext z; exact induction_on z fun x ↦ by simp

/-- If `T i` is eventually an isometry along `𝒰`, then `mapCLM 𝒰 T hT` is an isometry. -/
theorem isometry_mapCLM (𝒰 : Ultrafilter I) (T : ∀ i, X i →L[𝕜] Y i)
    (hT : BddAbove (Set.range fun i ↦ ‖T i‖))
    (hiso : ∀ᶠ i in (𝒰 : Filter I), Isometry (T i)) : Isometry (mapCLM 𝒰 T hT) :=
  AddMonoidHomClass.isometry_of_norm (mapCLM 𝒰 T hT) fun z ↦ induction_on z fun x ↦
    tendsto_nhds_unique (tendsto_norm_mapCLM_mk 𝒰 T hT x) <| (tendsto_norm x).congr'
      (hiso.mono fun i hi ↦ (hi.norm_map_of_map_zero (map_zero (T i)) (x i)).symm)
end MapCLM

/-! ### Diagonal isometric embedding and scalar ultrapower benchmark -/
section Ultrapower
variable {I : Type u} {E : Type v} [NormedAddCommGroup E]

/-- Constant `lp` representative `i ↦ a` in `lp (fun _ : I ↦ E) ∞`. -/
def constLp (I : Type u) (a : E) : lp (fun _ : I ↦ E) ∞ :=
  ⟨fun _ ↦ a, memℓp_infty ⟨‖a‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩⟩

@[simp] theorem constLp_apply (I : Type u) (a : E) (i : I) : constLp I a i = a := by rfl

/-- Canonical diagonal embedding `E → BanachUltraproduct 𝒰 (fun _ ↦ E)`. -/
def const (𝒰 : Ultrafilter I) (a : E) : BanachUltraproduct 𝒰 (fun _ ↦ E) := mk 𝒰 (constLp I a)

theorem const_def (𝒰 : Ultrafilter I) (a : E) : const 𝒰 a = mk 𝒰 (constLp I a) := by rfl

/-- Agreement between `const 𝒰 a` and `mkOfBounded`. -/
theorem const_eq_mkOfBounded (𝒰 : Ultrafilter I) (a : E)
    (ha : Memℓp (fun _ : I ↦ a) ∞ := memℓp_infty ⟨‖a‖, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩) :
    const 𝒰 a = mkOfBounded 𝒰 (fun _ : I ↦ a) ha := by rfl

@[simp] theorem const_zero (𝒰 : Ultrafilter I) : const 𝒰 (0 : E) = 0 := by
  rw [const_def]; exact mk_eq_zero_iff.2 (by simp [constLp_apply])

@[simp] theorem const_add (𝒰 : Ultrafilter I) (a b : E) :
    const 𝒰 (a + b) = const 𝒰 a + const 𝒰 b := by
  rw [const_def, show constLp I (a + b) = constLp I a + constLp I b by ext; rfl,
    mk_add, const_def, const_def]

@[simp] theorem const_neg (𝒰 : Ultrafilter I) (a : E) : const 𝒰 (-a) = -const 𝒰 a := by
  rw [const_def, show constLp I (-a) = -constLp I a by ext; rfl, mk_neg, const_def]

@[simp] theorem const_sub (𝒰 : Ultrafilter I) (a b : E) :
    const 𝒰 (a - b) = const 𝒰 a - const 𝒰 b := by
  rw [const_def, show constLp I (a - b) = constLp I a - constLp I b by ext; rfl,
    mk_sub, const_def, const_def]

@[simp] theorem const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 E] (𝒰 : Ultrafilter I)
    (c : 𝕜) (a : E) : const 𝒰 (c • a) = c • const 𝒰 a := by
  rw [const_def, show constLp I (c • a) = c • constLp I a by ext; rfl, mk_smul, const_def]

@[simp] theorem norm_const (𝒰 : Ultrafilter I) (a : E) : ‖const 𝒰 a‖ = ‖a‖ :=
  norm_mk_eq_of_tendsto tendsto_const_nhds

/-- The diagonal map `const 𝒰` is an isometry. -/
theorem isometry_const (𝒰 : Ultrafilter I) :
    Isometry (const 𝒰 : E → BanachUltraproduct 𝒰 (fun _ : I ↦ E)) :=
  AddMonoidHomClass.isometry_of_norm
    (f := ({ toFun := const 𝒰, map_zero' := const_zero 𝒰, map_add' := const_add 𝒰 } :
      E →+ BanachUltraproduct 𝒰 (fun _ ↦ E))) (norm_const 𝒰)

/-- Injectivity of the diagonal map `const 𝒰`. -/
theorem const_injective (𝒰 : Ultrafilter I) :
    Function.Injective (const 𝒰 : E → BanachUltraproduct 𝒰 (fun _ ↦ E)) :=
  (isometry_const 𝒰).injective

/-- Nontriviality of `BanachUltraproduct 𝒰 (fun _ ↦ E)` when `E` is nontrivial. -/
instance instNontrivial {𝒰 : Ultrafilter I} [Nontrivial E] :
    Nontrivial (BanachUltraproduct 𝒰 (fun _ ↦ E)) := (const_injective 𝒰).nontrivial
end Ultrapower

/-- Bundled `𝕜`-linear isometric embedding `E →ₗᵢ[𝕜] BanachUltraproduct 𝒰 (fun _ ↦ E)`. -/
def constLinearIsometry (𝕜 : Type*) [NormedField 𝕜] {I : Type u} (𝒰 : Ultrafilter I)
    (E : Type v) [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    E →ₗᵢ[𝕜] BanachUltraproduct 𝒰 (fun _ ↦ E) where
  toFun := const 𝒰; map_add' := const_add 𝒰; map_smul' := const_smul 𝒰
  norm_map' := norm_const 𝒰

@[simp] theorem constLinearIsometry_apply (𝕜 : Type*) [NormedField 𝕜] {I : Type u}
    (𝒰 : Ultrafilter I) (E : Type v) [NormedAddCommGroup E] [NormedSpace 𝕜 E] (a : E) :
    constLinearIsometry 𝕜 𝒰 E a = const 𝒰 a := by rfl

/-- Surjectivity of `const 𝒰 : ℝ → BanachUltraproduct 𝒰 (fun _ ↦ ℝ)` by compactness. -/
theorem const_surjective_real {I : Type u} (𝒰 : Ultrafilter I) :
    Function.Surjective (const 𝒰 : ℝ → BanachUltraproduct 𝒰 (fun _ ↦ ℝ)) := fun z ↦
  induction_on z fun x ↦ by
    obtain ⟨c, _, hc⟩ := exists_tendsto_Icc 𝒰 (f := fun i ↦ x i) (a := -‖x‖) (b := ‖x‖) fun i ↦
      abs_le.1 <| by
        simpa only [Real.norm_eq_abs] using lp.norm_apply_le_norm ENNReal.top_ne_zero x i
    refine ⟨c, mk_eq_iff.2 ?_⟩
    simpa [sub_self] using (tendsto_const_nhds (x := c).sub hc).norm

/-- **Scalar ultrapower benchmark**: canonical linear isometric equivalence
`ℝ ≃ₗᵢ[ℝ] BanachUltraproduct 𝒰 (fun _ ↦ ℝ)`. -/
def ultrapowerRealEquiv {I : Type u} (𝒰 : Ultrafilter I) :
    ℝ ≃ₗᵢ[ℝ] BanachUltraproduct 𝒰 (fun _ ↦ ℝ) :=
  LinearIsometryEquiv.ofSurjective (constLinearIsometry ℝ 𝒰 ℝ) (const_surjective_real 𝒰)

@[simp] theorem ultrapowerRealEquiv_apply {I : Type u} (𝒰 : Ultrafilter I) (c : ℝ) :
    ultrapowerRealEquiv 𝒰 c = const 𝒰 c :=
  congrFun (LinearIsometryEquiv.coe_ofSurjective _ _) c

/-- Every `x : lp (fun _ : I ↦ ℝ) ∞` converges along `𝒰` to
`(ultrapowerRealEquiv 𝒰).symm (mk 𝒰 x)`. -/
theorem tendsto_ultrapowerRealEquiv_symm_mk {I : Type u} (𝒰 : Ultrafilter I)
    (x : lp (fun _ : I ↦ ℝ) ∞) :
    Tendsto (fun i ↦ x i) (𝒰 : Filter I) (𝓝 ((ultrapowerRealEquiv 𝒰).symm (mk 𝒰 x))) := by
  set c := (ultrapowerRealEquiv 𝒰).symm (mk 𝒰 x)
  have hmk : const 𝒰 c = mk 𝒰 x := by
    rw [← ultrapowerRealEquiv_apply 𝒰 c]
    exact (ultrapowerRealEquiv 𝒰).apply_symm_apply (mk 𝒰 x)
  have hsub : Tendsto (fun i ↦ c - x i) (𝒰 : Filter I) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.2 (mk_eq_iff.1 hmk)
  simpa using tendsto_const_nhds (x := c).sub hsub

end BanachUltraproduct
end NormedSpace
