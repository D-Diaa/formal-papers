module

public import PaperLib.Dynamics.Algebraic.AlgebraicDCC
public import PaperLib.Dynamics.Algebraic.HaarMixing

import PaperLib.Dynamics.Algebraic.LaurentL2Annihilation
import PaperLib.Topology.Algebra.PontryaginDual.SchefferCohomology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Affine Rigidity Pillars for Connected Compact Abelian Dynamical Systems

Unconditional proofs (under standard Lean axioms) and base-case and hypothesis-sharpness
witnesses for affine rigidity of continuous equivariant self-maps of compact connected Hausdorff
abelian groups:

1. **Bhattacharya's affine rigidity theorem** (Bhattacharya 2000, Corollary 1): let $X$ be a
   connected compact Hausdorff abelian topological group equipped with a continuous uniformly
   expansive action of a group $G$ by continuous group automorphisms. Then every continuous
   $G$-equivariant self-map $\tau : X \to X$ is group-affine: $\tau(x) = \alpha(x) b$ for a
   continuous endomorphism $\alpha : X \to X$ and $b \in X$.
2. **Bhattacharya–Ward affine rigidity theorem** (Bhattacharya–Ward 2005, Theorem 1.1): for any
   $d \in \mathbb{N}$ and any connected compact Hausdorff abelian topological group $X$ equipped
   with a continuous $\mathbb{Z}^d$-action by group automorphisms that is strongly mixing with
   respect to Haar probability measure and has finite $\mathbb{Z}^d$ topological entropy, every
   continuous $\mathbb{Z}^d$-equivariant self-map $\tau : X \to X$ is group-affine.

Base cases and hypothesis-sharpness witnesses (under standard Lean axioms) in this module:
- `Dynamics.isGroupAffineMap_of_subsingleton` and
  `Dynamics.isGroupAffineMap_zd_zero_of_connected_finiteEntropy`: exact $d = 0$ and trivial-group
  base cases proved without mixing or expansivity.
- `Dynamics.exists_continuous_equivariant_injective_not_isAddGroupAffineMap_torus_trivial`:
  sharpness counterexample showing that on `UnitAddCircle` with the trivial $\mathbb{Z}$-action
  (connected, compact metrizable abelian, finite entropy, a.d.c.c., but neither expansive nor
  mixing), there exists a continuous $\mathbb{Z}$-equivariant homeomorphism
  $\tau : \mathbb{T} \to \mathbb{T}$ that is **not** additive-group-affine.
- `Dynamics.exists_continuous_equivariant_injective_not_isAddGroupAffineMap_zmod4_shift`:
  sharpness counterexample showing that connectedness cannot be omitted from either affine
  rigidity theorem: on the full $\mathbb{Z}$-shift $(\mathbb{Z}/4\mathbb{Z})^{\mathbb{Z}}$
  (compact metrizable abelian, $0$-dimensional, uniformly expansive, mixing, a.d.c.c., finite
  entropy, but totally disconnected), the coordinatewise permutation swapping $1 \leftrightarrow 2$
  is a continuous $\mathbb{Z}$-equivariant homeomorphism that is **not** additive-group-affine.

## Main declarations

- `Dynamics.isGroupAffineMap_of_isUniformlyExpansive_connected`,
  `Dynamics.isAddGroupAffineMap_of_isUniformlyExpansive_connected`: Bhattacharya's affine rigidity
  theorem and additive form.
- `Dynamics.isGroupAffineMap_zd_of_connected_mixing_finiteEntropy`,
  `Dynamics.isAddGroupAffineMap_zd_of_connected_addMixing_finiteEntropy`,
  `Dynamics.isSurjunctive_zd_of_connected_mixing_aDCC_finiteEntropy`,
  `Dynamics.isSurjunctive_zd_of_connected_addMixing_addADCC_finiteEntropy`: Bhattacharya–Ward
  affine rigidity theorem for all $d \in \mathbb{N}$, additive form, and surjunctivity corollaries.
- `Dynamics.isGroupAffineMap_of_subsingleton`,
  `Dynamics.isGroupAffineMap_zd_zero_of_connected_finiteEntropy`,
  `Dynamics.exists_continuous_equivariant_injective_not_isAddGroupAffineMap_torus_trivial`,
  `Dynamics.exists_continuous_equivariant_injective_not_isAddGroupAffineMap_zmod4_shift`:
  base-case and hypothesis-sharpness witnesses.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace UniformSpace
open scoped Topology Uniformity

namespace Dynamics

/-! ### Base cases and hypothesis-sharpness witnesses (under standard Lean axioms) -/

section StandardLeanAxiomsBaseAndSharpness

/-- Base case: on a subsingleton topological group, every self-map is group-affine. -/
theorem isGroupAffineMap_of_subsingleton {X : Type*} [TopologicalSpace X] [Group X]
    [Subsingleton X] (τ : X → X) : IsGroupAffineMap τ :=
  ⟨ContinuousMonoidHom.id X, 1, fun _ ↦ Subsingleton.elim _ _⟩

/-- The $d = 0$ base case of Bhattacharya–Ward affine rigidity (under standard Lean axioms): a
connected compact Hausdorff group with finite $\mathbb{Z}^0$-topological entropy is a
subsingleton, so every self-map is group-affine. -/
theorem isGroupAffineMap_zd_zero_of_connected_finiteEntropy {X : Type*} [Group X]
    [UniformSpace X] [T2Space X] [ConnectedSpace X]
    [MulDistribMulAction (Multiplicative (Fin 0 → ℤ)) X]
    (hent : HasFiniteTopologicalEntropy 0 X) (τ : X → X) : IsGroupAffineMap τ := by
  have : Finite X := (hasFiniteTopologicalEntropy_zero_iff (X := X)).mp hent
  have : DiscreteTopology X := inferInstance
  have : Subsingleton X := by
    refine ⟨fun x y ↦ ?_⟩
    have hclopen : IsClopen ({x} : Set X) := ⟨isClosed_discrete _, isOpen_discrete _⟩
    have huniv : ({x} : Set X) = Set.univ :=
      (isClopen_iff.mp hclopen).resolve_left (Set.singleton_ne_empty x)
    exact (Set.mem_singleton_iff.mp (huniv ▸ Set.mem_univ y)).symm
  exact isGroupAffineMap_of_subsingleton τ

private noncomputable def nonlinearCircleMapAux (t : ℝ) : ℝ :=
  t + (1 / (4 * Real.pi)) * Real.sin (2 * Real.pi * t)

private lemma nonlinearCircleMapAux_strictMono : StrictMono nonlinearCircleMapAux := by
  intro a b hab
  unfold nonlinearCircleMapAux
  have hsin_le : |Real.sin (2 * Real.pi * b) - Real.sin (2 * Real.pi * a)| ≤
      2 * Real.pi * (b - a) := by
    calc |Real.sin (2 * Real.pi * b) - Real.sin (2 * Real.pi * a)|
        ≤ |2 * Real.pi * b - 2 * Real.pi * a| := Real.abs_sin_sub_sin_le _ _
      _ = |2 * Real.pi * (b - a)| := by ring_nf
      _ = 2 * Real.pi * (b - a) := abs_of_pos (mul_pos Real.two_pi_pos (sub_pos.mpr hab))
  have hpi : (0 : ℝ) < 4 * Real.pi := by positivity
  have hterm : |1 / (4 * Real.pi) * (Real.sin (2 * Real.pi * b) - Real.sin (2 * Real.pi * a))| ≤
      (b - a) / 2 := by
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hpi)]
    calc 1 / (4 * Real.pi) * |Real.sin (2 * Real.pi * b) - Real.sin (2 * Real.pi * a)|
        ≤ 1 / (4 * Real.pi) * (2 * Real.pi * (b - a)) :=
          mul_le_mul_of_nonneg_left hsin_le (one_div_nonneg.mpr hpi.le)
      _ = (b - a) / 2 := by field_simp; ring
  have hlower := (abs_le.mp hterm).1
  linarith

private lemma continuous_nonlinearCircleMapAux : Continuous nonlinearCircleMapAux := by
  unfold nonlinearCircleMapAux
  fun_prop

private noncomputable def nonlinearTorusMap : UnitAddCircle → UnitAddCircle :=
  Quotient.lift (fun t : ℝ ↦ (nonlinearCircleMapAux t : UnitAddCircle)) fun a b hab ↦ by
    obtain ⟨k, hk⟩ := (QuotientAddGroup.leftRel_apply.mp hab)
    have hba : b = a + (k : ℝ) := by
      have : (k : ℝ) = -a + b := by simpa using hk
      linarith
    have hshift : ∀ m : ℤ, nonlinearCircleMapAux (a + m) = nonlinearCircleMapAux a + m := fun m ↦ by
      unfold nonlinearCircleMapAux
      have hsin : Real.sin (2 * Real.pi * (a + m)) = Real.sin (2 * Real.pi * a) := by
        rw [mul_add, mul_comm (2 * Real.pi) (m : ℝ), Real.sin_add_int_mul_two_pi]
      rw [hsin]; ring
    rw [hba, hshift k, QuotientAddGroup.mk_add]
    have hk0 : ((k : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k, by simp⟩
    rw [hk0, add_zero]

private lemma nonlinearTorusMap_coe (t : ℝ) :
    nonlinearTorusMap (t : UnitAddCircle) = (nonlinearCircleMapAux t : UnitAddCircle) := rfl

private lemma continuous_nonlinearTorusMap : Continuous nonlinearTorusMap :=
  continuous_quot_lift _ (continuous_quotient_mk'.comp continuous_nonlinearCircleMapAux)

private lemma injective_nonlinearTorusMap : Function.Injective nonlinearTorusMap := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [nonlinearTorusMap_coe, nonlinearTorusMap_coe, QuotientAddGroup.eq] at hxy
  obtain ⟨k, hk⟩ := hxy
  have hdiff : nonlinearCircleMapAux b - nonlinearCircleMapAux a = (k : ℝ) := by
    have : (k : ℝ) = -nonlinearCircleMapAux a + nonlinearCircleMapAux b := by simpa using hk
    linarith
  have hshift : nonlinearCircleMapAux (a + k) = nonlinearCircleMapAux a + k := by
    unfold nonlinearCircleMapAux
    have hsin : Real.sin (2 * Real.pi * (a + k)) = Real.sin (2 * Real.pi * a) := by
      rw [mul_add, mul_comm (2 * Real.pi) (k : ℝ), Real.sin_add_int_mul_two_pi]
    rw [hsin]; ring
  have hba : b = a + k := nonlinearCircleMapAux_strictMono.injective (by linarith)
  rw [QuotientAddGroup.eq]
  exact ⟨k, by simp [hba]⟩

private lemma not_isAddGroupAffineMap_nonlinearTorusMap :
    ¬ IsAddGroupAffineMap nonlinearTorusMap := by
  rintro ⟨α, b, hτ⟩
  have h0 : nonlinearTorusMap 0 = 0 := by
    change nonlinearTorusMap ((0 : ℝ) : UnitAddCircle) = 0
    rw [nonlinearTorusMap_coe]
    simp [nonlinearCircleMapAux]
  have hb : b = 0 := by
    have := hτ 0
    rw [h0, map_zero, zero_add] at this
    exact this.symm
  have hhalf : nonlinearTorusMap ((1 / 2 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
    rw [nonlinearTorusMap_coe]
    unfold nonlinearCircleMapAux
    have hsin : Real.sin (2 * Real.pi * (1 / 2)) = 0 := by
      rw [show (2 : ℝ) * Real.pi * (1 / 2) = Real.pi by ring, Real.sin_pi]
    rw [hsin, mul_zero, add_zero]
  have hquarter_add :
      ((1 / 4 : ℝ) : UnitAddCircle) + ((1 / 4 : ℝ) : UnitAddCircle) =
        ((1 / 2 : ℝ) : UnitAddCircle) := by
    rw [← QuotientAddGroup.mk_add]
    congr 1; norm_num
  have h2q : nonlinearTorusMap ((1 / 4 : ℝ) : UnitAddCircle) +
      nonlinearTorusMap ((1 / 4 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
    calc nonlinearTorusMap ((1 / 4 : ℝ) : UnitAddCircle) +
          nonlinearTorusMap ((1 / 4 : ℝ) : UnitAddCircle)
      _ = α ((1 / 4 : ℝ) : UnitAddCircle) + α ((1 / 4 : ℝ) : UnitAddCircle) := by
            rw [hτ, hb, add_zero]
      _ = α (((1 / 4 : ℝ) : UnitAddCircle) + ((1 / 4 : ℝ) : UnitAddCircle)) := (map_add α _ _).symm
      _ = α ((1 / 2 : ℝ) : UnitAddCircle) + b := by rw [hquarter_add, hb, add_zero]
      _ = nonlinearTorusMap ((1 / 2 : ℝ) : UnitAddCircle) := (hτ _).symm
      _ = ((1 / 2 : ℝ) : UnitAddCircle) := hhalf
  rw [nonlinearTorusMap_coe, ← QuotientAddGroup.mk_add] at h2q
  have hval : nonlinearCircleMapAux (1 / 4) = 1 / 4 + 1 / (4 * Real.pi) := by
    unfold nonlinearCircleMapAux
    have hsin : Real.sin (2 * Real.pi * (1 / 4)) = 1 := by
      rw [show (2 : ℝ) * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    rw [hsin, mul_one]
  rw [hval, QuotientAddGroup.eq] at h2q
  obtain ⟨k, hk⟩ := h2q
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hterm : (k : ℝ) = -(1 / (2 * Real.pi)) := by
    have : (k : ℝ) = -(1 / 4 + 1 / (4 * Real.pi) + (1 / 4 + 1 / (4 * Real.pi))) + 1 / 2 := by
      simpa using hk
    have hpi0 : Real.pi ≠ 0 := by linarith
    field_simp at this ⊢
    linarith
  have hneg : (k : ℝ) < 0 := by
    rw [hterm]
    have : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
    linarith
  have hgt : (-1 : ℝ) < (k : ℝ) := by
    rw [hterm]
    have : 1 / (2 * Real.pi) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    linarith
  have hk_lt : k < 0 := by exact_mod_cast hneg
  have hk_gt : -1 < k := by exact_mod_cast hgt
  omega

/-- **Hypothesis sharpness (expansivity / mixing cannot be omitted)**: on the connected
$1$-dimensional compact metrizable abelian group `UnitAddCircle` ($\mathbb{R}/\mathbb{Z}$)
equipped with the trivial $\mathbb{Z}$-action, the map
$\tau([t]) = [t + \tfrac{1}{4\pi}\sin(2\pi t)]$ is a continuous, injective,
$\mathbb{Z}$-equivariant self-map that is **not** additive-group-affine. -/
theorem exists_continuous_equivariant_injective_not_isAddGroupAffineMap_torus_trivial :
    let act : DistribMulAction (Multiplicative (Fin 1 → ℤ)) UnitAddCircle :=
      { smul := fun _ x ↦ x
        one_smul := fun _ ↦ rfl
        mul_smul := fun _ _ _ ↦ rfl
        smul_zero := fun _ ↦ rfl
        smul_add := fun _ _ _ ↦ rfl }
    ∃ τ : UnitAddCircle → UnitAddCircle,
      Continuous τ ∧
        @IsEquivariant (Multiplicative (Fin 1 → ℤ)) UnitAddCircle UnitAddCircle
          act.toSMul act.toSMul τ ∧
        Function.Injective τ ∧ ¬ IsAddGroupAffineMap τ :=
  ⟨nonlinearTorusMap, continuous_nonlinearTorusMap, fun _ _ ↦ rfl,
    injective_nonlinearTorusMap, not_isAddGroupAffineMap_nonlinearTorusMap⟩

private def swapOneTwoZMod4 : ZMod 4 → ZMod 4 := fun a ↦
  if a = 1 then 2 else if a = 2 then 1 else a

private lemma swapOneTwoZMod4_involutive : Function.Involutive swapOneTwoZMod4 := by
  intro a; fin_cases a <;> rfl

private def swapOneTwoShift4 :
    ShiftSpace (Multiplicative (Fin 1 → ℤ)) (ZMod 4) →
      ShiftSpace (Multiplicative (Fin 1 → ℤ)) (ZMod 4) :=
  fun x ↦ ShiftSpace.ofFun fun g ↦ swapOneTwoZMod4 (x g)

/-- **Hypothesis sharpness (connectedness cannot be omitted)**: on the totally disconnected
compact metrizable abelian $\mathbb{Z}$-shift $(\mathbb{Z}/4\mathbb{Z})^{\mathbb{Z}}$ (which is
$0$-dimensional, uniformly expansive, mixing, satisfies a.d.c.c., and has finite topological
entropy $\log 4$), applying the transposition $1 \leftrightarrow 2$ coordinatewise yields a
continuous, injective, $\mathbb{Z}$-equivariant self-map that is **not** additive-group-affine. -/
theorem exists_continuous_equivariant_injective_not_isAddGroupAffineMap_zmod4_shift :
    ∃ τ : ShiftSpace (Multiplicative (Fin 1 → ℤ)) (ZMod 4) →
        ShiftSpace (Multiplicative (Fin 1 → ℤ)) (ZMod 4),
      Continuous τ ∧ IsEquivariant (Multiplicative (Fin 1 → ℤ)) τ ∧
        Function.Injective τ ∧ ¬ IsAddGroupAffineMap τ := by
  refine ⟨swapOneTwoShift4, ?_, ?_, ?_, ?_⟩
  · exact continuous_pi fun g ↦
      continuous_of_discreteTopology.comp (ShiftSpace.continuous_eval g)
  · intro γ x
    ext g
    rfl
  · intro x y hxy
    ext g
    have hg := congrArg (fun z : ShiftSpace (Multiplicative (Fin 1 → ℤ)) (ZMod 4) ↦ z g) hxy
    exact swapOneTwoZMod4_involutive.injective hg
  · rintro ⟨α, b, hτ⟩
    have h0 : swapOneTwoShift4 0 = 0 := by
      ext g; change swapOneTwoZMod4 0 = 0; rfl
    have hb : b = 0 := by
      have := hτ 0
      rw [h0, map_zero, zero_add] at this
      exact this.symm
    let c1 : ShiftSpace (Multiplicative (Fin 1 → ℤ)) (ZMod 4) := ShiftSpace.ofFun fun _ ↦ 1
    let c2 : ShiftSpace (Multiplicative (Fin 1 → ℤ)) (ZMod 4) := ShiftSpace.ofFun fun _ ↦ 2
    have hc12 : c1 + c1 = c2 := by
      ext g; change (1 : ZMod 4) + 1 = 2; decide
    have hτ1 : swapOneTwoShift4 c1 = c2 := by
      ext g; change swapOneTwoZMod4 1 = 2; rfl
    have hτ2 : swapOneTwoShift4 c2 = c1 := by
      ext g; change swapOneTwoZMod4 2 = 1; rfl
    have hlin : swapOneTwoShift4 c2 = swapOneTwoShift4 c1 + swapOneTwoShift4 c1 := by
      rw [← hc12, hτ, hτ, hb, add_zero, add_zero, map_add]
    rw [hτ2, hτ1] at hlin
    have hval := congrArg (fun z : ShiftSpace (Multiplicative (Fin 1 → ℤ)) (ZMod 4) ↦
      z (1 : Multiplicative (Fin 1 → ℤ))) hlin
    change (1 : ZMod 4) = (2 : ZMod 4) + 2 at hval
    revert hval; decide

end StandardLeanAxiomsBaseAndSharpness

/-! ### Bhattacharya's affine rigidity theorem (2000, Corollary 1) -/

section BhattacharyaAffineRigidity

/-- **Bhattacharya's affine rigidity theorem** (Siddhartha Bhattacharya, *Orbit equivalence and
topological conjugacy of affine actions on compact abelian groups*, Monatsh. Math. **129** (2000),
89–96, Corollary 1): let $X$ be a connected compact Hausdorff abelian topological group equipped
with a continuous uniformly expansive action of a group $G$ by continuous group automorphisms. Then
every continuous $G$-equivariant self-map $\tau : X \to X$ is group-affine:
$\tau(x) = \alpha(x) b$ for a continuous group endomorphism $\alpha : X \to X$ and $b \in X$. -/
theorem isGroupAffineMap_of_isUniformlyExpansive_connected
    (G X : Type*) [Group G] [CommGroup X] [UniformSpace X] [IsTopologicalGroup X]
    [CompactSpace X] [T2Space X] [ConnectedSpace X]
    [MulDistribMulAction G X] [ContinuousConstSMul G X]
    (hexp : IsUniformlyExpansive G X)
    {τ : X → X} (hcont : Continuous τ) (hequiv : IsEquivariant G τ) :
    IsGroupAffineMap τ := by
  obtain ⟨α, δ, _, flow, hτ, _, _, _, _, _, _, _, hflow_cont, hflow0, hflow1,
    hflow_add, hflow_equiv⟩ :=
    PontryaginDual.exists_schefferEquivariantDecomposition hcont hequiv
  obtain ⟨U, hU, hsep⟩ := hexp
  obtain ⟨V, hVU, hV_open, h1V⟩ := _root_.mem_nhds_iff.mp (mem_nhds_right (1 : X) hU)
  let W : Set (ℝ × X) := (fun p : ℝ × X ↦ flow p.1 p.2) ⁻¹' V
  have hW_open : IsOpen W := hV_open.preimage hflow_cont
  have hsub_W : ({(0 : ℝ)} ×ˢ (Set.univ : Set X)) ⊆ W := by
    rintro ⟨t, x⟩ ⟨ht, _⟩
    change t = 0 at ht
    rw [ht]
    change flow 0 x ∈ V
    simpa [hflow0 x] using h1V
  obtain ⟨u, v, hu_open, _, h0u, huniv_v, huv_W⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hW_open hsub_W
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hu_open 0 (h0u rfl)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
  let N : ℕ := n + 1
  let t₀ : ℝ := 1 / (N : ℝ)
  have ht₀_mem : t₀ ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    simpa [t₀, N] using hn
  have hflow_t₀ : ∀ x : X, flow t₀ x = 1 := fun x ↦ hsep (flow t₀ x) 1 fun g ↦ by
    rw [smul_one, ← hflow_equiv t₀ g x]
    have hp : (t₀, g • x) ∈ u ×ˢ v := ⟨hball ht₀_mem, huniv_v (Set.mem_univ (g • x))⟩
    exact hVU (huv_W hp)
  have hflow_mul : ∀ (k : ℕ) (x : X), flow ((k : ℝ) * t₀) x = (flow t₀ x) ^ k := by
    intro k x
    induction k with
    | zero => simp [hflow0 x]
    | succ k ih =>
      have hkt : (((k + 1 : ℕ) : ℝ) * t₀) = (k : ℝ) * t₀ + t₀ := by push_cast; ring
      rw [hkt, hflow_add, ih, pow_succ]
  have hδ_one : ∀ x : X, δ x = 1 := fun x ↦ by
    have hN1 : (N : ℝ) * t₀ = 1 := by
      dsimp only [t₀]
      exact mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    calc δ x = flow 1 x := (hflow1 x).symm
      _ = flow ((N : ℝ) * t₀) x := by rw [hN1]
      _ = (flow t₀ x) ^ N := hflow_mul N x
      _ = 1 ^ N := by rw [hflow_t₀ x]
      _ = 1 := one_pow N
  exact ⟨α, τ 1, fun x ↦ by rw [hτ x, hδ_one x, mul_one]⟩

/-- Additive form of Bhattacharya's affine rigidity theorem
(`isGroupAffineMap_of_isUniformlyExpansive_connected`). -/
theorem isAddGroupAffineMap_of_isUniformlyExpansive_connected
    (G X : Type*) [Group G] [AddCommGroup X] [UniformSpace X] [IsTopologicalAddGroup X]
    [CompactSpace X] [T2Space X] [ConnectedSpace X]
    [DistribMulAction G X] [ContinuousConstSMul G X]
    (hexp : IsUniformlyExpansive G X)
    {τ : X → X} (hcont : Continuous τ) (hequiv : IsEquivariant G τ) :
    IsAddGroupAffineMap τ := by
  let _ : MulDistribMulAction G (Multiplicative X) :=
    { smul := fun g x ↦ Multiplicative.ofAdd (g • x.toAdd)
      one_smul := fun x ↦ congrArg Multiplicative.ofAdd (one_smul G x.toAdd)
      mul_smul := fun g h x ↦ congrArg Multiplicative.ofAdd (mul_smul g h x.toAdd)
      smul_mul := fun g x y ↦ congrArg Multiplicative.ofAdd (smul_add g x.toAdd y.toAdd)
      smul_one := fun g ↦ congrArg Multiplicative.ofAdd (smul_zero g) }
  have : ContinuousConstSMul G (Multiplicative X) :=
    ⟨fun g ↦ continuous_ofAdd.comp ((continuous_const_smul g).comp continuous_toAdd)⟩
  have : CompactSpace (Multiplicative X) := inferInstanceAs (CompactSpace X)
  have : T2Space (Multiplicative X) := inferInstanceAs (T2Space X)
  have : ConnectedSpace (Multiplicative X) := inferInstanceAs (ConnectedSpace X)
  have hexp' : IsUniformlyExpansive G (Multiplicative X) := by
    obtain ⟨U, hU, hsep⟩ := hexp
    exact ⟨U, hU, fun a b hab ↦ congrArg Multiplicative.ofAdd (hsep a.toAdd b.toAdd hab)⟩
  let τ' : Multiplicative X → Multiplicative X := fun x ↦ Multiplicative.ofAdd (τ x.toAdd)
  have hcont' : Continuous τ' := continuous_ofAdd.comp (hcont.comp continuous_toAdd)
  have hequiv' : IsEquivariant G τ' := fun g x ↦ congrArg Multiplicative.ofAdd (hequiv g x.toAdd)
  obtain ⟨α, b, hα⟩ :=
    isGroupAffineMap_of_isUniformlyExpansive_connected G (Multiplicative X) hexp' hcont' hequiv'
  let αAdd : X →ₜ+ X :=
    { toFun := fun x ↦ Multiplicative.toAdd (α (Multiplicative.ofAdd x))
      map_zero' := congrArg Multiplicative.toAdd α.map_one
      map_add' := fun x y ↦ congrArg Multiplicative.toAdd
        (α.map_mul (Multiplicative.ofAdd x) (Multiplicative.ofAdd y))
      continuous_toFun := continuous_toAdd.comp (α.continuous.comp continuous_ofAdd) }
  exact ⟨αAdd, Multiplicative.toAdd b, fun x ↦ congrArg Multiplicative.toAdd
    (hα (Multiplicative.ofAdd x))⟩

end BhattacharyaAffineRigidity

/-! ### Bhattacharya–Ward affine rigidity theorem (2005, Theorem 1.1) -/

section BhattacharyaWardAffineRigidity

/-- **Bhattacharya–Ward affine rigidity theorem** (Siddhartha Bhattacharya and Thomas Ward,
*Finite entropy characterizes topological rigidity on connected groups*, Ergodic Theory Dynam.
Systems **25** (2005), no. 2, 365–373, Theorem 1.1): for every $d \in \mathbb{N}$ and every
connected compact Hausdorff abelian topological group $X$ equipped with a continuous
$\mathbb{Z}^d$-action by continuous group automorphisms that is strongly mixing with respect to
Haar probability measure and has finite $\mathbb{Z}^d$ topological entropy, every continuous
$\mathbb{Z}^d$-equivariant self-map $\tau : X \to X$ is group-affine. -/
theorem isGroupAffineMap_zd_of_connected_mixing_finiteEntropy
    (d : ℕ) (X : Type*) [CommGroup X] [UniformSpace X]
    [MeasurableSpace X] [BorelSpace X] [IsTopologicalGroup X] [CompactSpace X]
    [T2Space X] [ConnectedSpace X]
    [MulDistribMulAction (Multiplicative (Fin d → ℤ)) X]
    [ContinuousConstSMul (Multiplicative (Fin d → ℤ)) X]
    (hmix : IsMixing (Multiplicative (Fin d → ℤ)) X)
    (hent : HasFiniteTopologicalEntropy d X)
    {τ : X → X} (hcont : Continuous τ)
    (hequiv : IsEquivariant (Multiplicative (Fin d → ℤ)) τ) :
    IsGroupAffineMap τ := by
  classical
  obtain ⟨α, δ, θ, _, hτ, _, _, _, hδ_equiv, hθ1, hθ_exp, _, _, _, _, _, _⟩ :=
    PontryaginDual.exists_schefferEquivariantDecomposition hcont hequiv
  have hδ_one : ∀ x : X, δ x = 1 := fun x ↦ by
    by_contra hne
    obtain ⟨χ, hχx⟩ := PontryaginDual.exists_apply_ne_one hne
    obtain ⟨f, hf_ne, hf_one⟩ :=
      exists_ne_zero_laurentDualMul_eq_one_of_hasFiniteTopologicalEntropy hent χ
    let ψ : C(X, ℝ) := θ (Additive.ofMul χ)
    have hψ1 : ψ 1 = 0 := hθ1 χ
    let S_fun : X → ℝ := fun y ↦ ∑ m ∈ f.coeff.support,
      (f.coeff m : ℝ) * ψ ((Multiplicative.ofAdd (-m)) • y)
    have hS_cont : Continuous S_fun := by
      change Continuous fun y : X ↦ ∑ m ∈ f.coeff.support,
        (f.coeff m : ℝ) * ψ ((Multiplicative.ofAdd (-m)) • y)
      induction f.coeff.support using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (continuous_const.mul
          (ψ.continuous.comp (continuous_const_smul _))).add ih
    let S : C(X, ℝ) := ⟨S_fun, hS_cont⟩
    have hS_exp : Circle.exp.comp S = 1 := ContinuousMap.ext fun y ↦ by
      have heval1 : (PontryaginDual.laurentDualMul f χ) (δ y) = 1 := by
        rw [hf_one]; rfl
      have hexp_prod : (PontryaginDual.laurentDualMul f χ) (δ y) = Circle.exp (S y) := by
        rw [PontryaginDual.laurentDualMul_def, Finsupp.prod]
        let ev : PontryaginDual X →* Circle :=
          { toFun := fun ω ↦ ω (δ y), map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
        change ev (∏ m ∈ f.coeff.support,
          (PontryaginDual.precompSMul (Multiplicative.ofAdd m) χ) ^ f.coeff m) =
          Circle.exp (S y)
        rw [map_prod]
        have hterm : ∀ m ∈ f.coeff.support,
            ev ((PontryaginDual.precompSMul (Multiplicative.ofAdd m) χ) ^ f.coeff m) =
              Circle.exp ((f.coeff m : ℝ) * ψ ((Multiplicative.ofAdd (-m)) • y)) := fun m _ ↦ by
          rw [map_zpow]
          change (PontryaginDual.precompSMul (Multiplicative.ofAdd m) χ (δ y)) ^ f.coeff m = _
          rw [PontryaginDual.precompSMul_apply, ← ofAdd_neg,
            ← hδ_equiv (Multiplicative.ofAdd (-m)) y, hθ_exp χ, ← Circle.exp_zsmul, zsmul_eq_mul]
        rw [Finset.prod_congr rfl hterm]
        change (∏ m ∈ f.coeff.support,
          Circle.exp ((f.coeff m : ℝ) * ψ ((Multiplicative.ofAdd (-m)) • y))) =
          Circle.exp (∑ m ∈ f.coeff.support,
            (f.coeff m : ℝ) * ψ ((Multiplicative.ofAdd (-m)) • y))
        clear heval1 hf_one hS_cont S
        induction f.coeff.support using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, Circle.exp_add, ih]
      exact hexp_prod.symm.trans heval1
    have h0_exp : Circle.exp.comp (0 : C(X, ℝ)) = 1 := ContinuousMap.ext fun _ ↦ by simp
    obtain ⟨k, hk⟩ := ContinuousMap.exists_int_forall_eq_add_of_exp_comp_eq hS_exp h0_exp
    have hS1 : S 1 = 0 := by
      change ∑ m ∈ f.coeff.support,
        (f.coeff m : ℝ) * ψ ((Multiplicative.ofAdd (-m)) • (1 : X)) = 0
      simp [smul_one, hψ1]
    have hk0 : k = 0 := by
      have hk1 := hk 1
      rw [hS1, ContinuousMap.zero_apply, zero_add] at hk1
      have h0 : 2 * Real.pi * (k : ℝ) = 0 := hk1.symm
      exact Int.cast_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left Real.two_pi_pos.ne')
    have hS0 : ∀ y : X, S y = 0 := fun y ↦ by
      have hy := hk y
      rw [hk0, Int.cast_zero, mul_zero, ContinuousMap.zero_apply, zero_add] at hy
      exact hy
    let φ : C(X, ℂ) := ⟨fun y ↦ (ψ y : ℂ), Complex.continuous_ofReal.comp ψ.continuous⟩
    have hφ1 : φ 1 = 0 := by change ((ψ 1 : ℝ) : ℂ) = 0; simp [hψ1]
    have hann : ∀ y : X, ∑ m ∈ f.coeff.support,
        (f.coeff m : ℂ) * φ ((Multiplicative.ofAdd (-m)) • y) = 0 := fun y ↦ by
      have hcast : (∑ m ∈ f.coeff.support,
            (f.coeff m : ℂ) * φ ((Multiplicative.ofAdd (-m)) • y)) =
          ((S y : ℝ) : ℂ) := by
        change (∑ m ∈ f.coeff.support,
            (f.coeff m : ℂ) * ((ψ ((Multiplicative.ofAdd (-m)) • y) : ℝ) : ℂ)) =
          ((∑ m ∈ f.coeff.support,
            (f.coeff m : ℝ) * ψ ((Multiplicative.ofAdd (-m)) • y) : ℝ) : ℂ)
        push_cast; rfl
      rw [hcast, hS0 y, Complex.ofReal_zero]
    have hφx : φ x = 0 := eq_zero_of_laurent_annihilated_of_isMixing hmix hφ1 hf_ne hann x
    have hψx : ψ x = 0 := Complex.ofReal_eq_zero.mp hφx
    apply hχx
    rw [hθ_exp χ x]
    change Circle.exp (ψ x) = 1
    rw [hψx, Circle.exp_zero]
  exact ⟨α, τ 1, fun x ↦ by rw [hτ x, hδ_one x, mul_one]⟩

/-- Additive form of Bhattacharya–Ward affine rigidity for all dimensions $d \in \mathbb{N}$
(`isGroupAffineMap_zd_of_connected_mixing_finiteEntropy`). -/
theorem isAddGroupAffineMap_zd_of_connected_addMixing_finiteEntropy
    (d : ℕ) (X : Type*) [AddCommGroup X] [UniformSpace X]
    [MeasurableSpace X] [BorelSpace X] [IsTopologicalAddGroup X] [CompactSpace X]
    [T2Space X] [ConnectedSpace X]
    [DistribMulAction (Multiplicative (Fin d → ℤ)) X]
    [ContinuousConstSMul (Multiplicative (Fin d → ℤ)) X]
    (hmix : IsAddMixing (Multiplicative (Fin d → ℤ)) X)
    (hent : HasFiniteTopologicalEntropy d X)
    {τ : X → X} (hcont : Continuous τ)
    (hequiv : IsEquivariant (Multiplicative (Fin d → ℤ)) τ) :
    IsAddGroupAffineMap τ := by
  let G := Multiplicative (Fin d → ℤ)
  let _ : MulDistribMulAction G (Multiplicative X) :=
    { smul := fun g x ↦ Multiplicative.ofAdd (g • x.toAdd)
      one_smul := fun x ↦ congrArg Multiplicative.ofAdd (one_smul G x.toAdd)
      mul_smul := fun g h x ↦ congrArg Multiplicative.ofAdd (mul_smul g h x.toAdd)
      smul_mul := fun g x y ↦ congrArg Multiplicative.ofAdd (smul_add g x.toAdd y.toAdd)
      smul_one := fun g ↦ congrArg Multiplicative.ofAdd (smul_zero g) }
  have : ContinuousConstSMul G (Multiplicative X) :=
    ⟨fun g ↦ continuous_ofAdd.comp ((continuous_const_smul g).comp continuous_toAdd)⟩
  have : CompactSpace (Multiplicative X) := inferInstanceAs (CompactSpace X)
  have : T2Space (Multiplicative X) := inferInstanceAs (T2Space X)
  have : ConnectedSpace (Multiplicative X) := inferInstanceAs (ConnectedSpace X)
  let _ : MeasurableSpace (Multiplicative X) := borel (Multiplicative X)
  have : BorelSpace (Multiplicative X) := ⟨rfl⟩
  let eHomeo : X ≃ₜ Multiplicative X :=
    { toEquiv := Multiplicative.ofAdd
      continuous_toFun := continuous_ofAdd
      continuous_invFun := continuous_toAdd }
  let e : X ≃ᵐ Multiplicative X := eHomeo.toMeasurableEquiv
  have hmix' : IsMixing G (Multiplicative X) := by
    have hhaar : Measure.map e (addHaarProbMeasure X) = haarProbMeasure (Multiplicative X) := by
      have hprob : IsProbabilityMeasure (Measure.map e (addHaarProbMeasure X)) :=
        ⟨by rw [e.map_apply, preimage_univ, measure_univ]⟩
      have hmul : Measure.IsMulLeftInvariant (Measure.map e (addHaarProbMeasure X)) := ⟨fun g ↦ by
        rw [Measure.map_map (measurable_const_mul g) e.measurable]
        have hcomp : ((g * ·) ∘ ⇑e) = (⇑e ∘ (Multiplicative.toAdd g + ·)) := rfl
        rw [hcomp, ← Measure.map_map e.measurable (measurable_const_add _),
          map_add_left_eq_self (addHaarProbMeasure X) (Multiplicative.toAdd g)]⟩
      have hH : Measure.IsHaarMeasure (Measure.map e (addHaarProbMeasure X)) :=
        Measure.isHaarMeasure_of_isCompact_nonempty_interior _ Set.univ isCompact_univ
          (by simp) (by simp) (by simp)
      exact haarProbMeasure_unique (Measure.map e (addHaarProbMeasure X))
    exact IsMeasureMixing.of_equivariant_measurableEquiv e (fun _ _ ↦ rfl) hhaar hmix
  have hent' : HasFiniteTopologicalEntropy d (Multiplicative X) :=
    (hasFiniteTopologicalEntropy_iff_of_equivariant_homeomorph eHomeo (fun _ _ ↦ rfl)).mp hent
  let τ' : Multiplicative X → Multiplicative X := fun x ↦ Multiplicative.ofAdd (τ x.toAdd)
  have hcont' : Continuous τ' := continuous_ofAdd.comp (hcont.comp continuous_toAdd)
  have hequiv' : IsEquivariant G τ' := fun g x ↦ congrArg Multiplicative.ofAdd (hequiv g x.toAdd)
  obtain ⟨α, b, hα⟩ :=
    isGroupAffineMap_zd_of_connected_mixing_finiteEntropy d (Multiplicative X)
      hmix' hent' hcont' hequiv'
  let αAdd : X →ₜ+ X :=
    { toFun := fun x ↦ Multiplicative.toAdd (α (Multiplicative.ofAdd x))
      map_zero' := congrArg Multiplicative.toAdd α.map_one
      map_add' := fun x y ↦ congrArg Multiplicative.toAdd
        (α.map_mul (Multiplicative.ofAdd x) (Multiplicative.ofAdd y))
      continuous_toFun := continuous_toAdd.comp (α.continuous.comp continuous_ofAdd) }
  exact ⟨αAdd, Multiplicative.toAdd b, fun x ↦ congrArg Multiplicative.toAdd
    (hα (Multiplicative.ofAdd x))⟩

/-- Surjunctivity of mixing connected finite-entropy algebraic $\mathbb{Z}^d$-actions with
a.d.c.c., combining `isGroupAffineMap_zd_of_connected_mixing_finiteEntropy` with
`HasAlgebraicDCC.surjective_affine_of_injective`. -/
theorem isSurjunctive_zd_of_connected_mixing_aDCC_finiteEntropy
    {d : ℕ} {X : Type*} [CommGroup X] [UniformSpace X]
    [MeasurableSpace X] [BorelSpace X] [IsTopologicalGroup X] [CompactSpace X]
    [T2Space X] [ConnectedSpace X]
    [MulDistribMulAction (Multiplicative (Fin d → ℤ)) X]
    [ContinuousConstSMul (Multiplicative (Fin d → ℤ)) X]
    (hmix : IsMixing (Multiplicative (Fin d → ℤ)) X)
    (hdcc : HasAlgebraicDCC (Multiplicative (Fin d → ℤ)) X)
    (hent : HasFiniteTopologicalEntropy d X) :
    IsSurjunctive (Multiplicative (Fin d → ℤ)) X := fun _ hcont hequiv hinj ↦
  hdcc.surjective_affine_of_injective
    (isGroupAffineMap_zd_of_connected_mixing_finiteEntropy d X hmix hent hcont hequiv)
    hequiv hinj

/-- Additive form of `isSurjunctive_zd_of_connected_mixing_aDCC_finiteEntropy`. -/
theorem isSurjunctive_zd_of_connected_addMixing_addADCC_finiteEntropy
    {d : ℕ} {X : Type*} [AddCommGroup X] [UniformSpace X]
    [MeasurableSpace X] [BorelSpace X] [IsTopologicalAddGroup X] [CompactSpace X]
    [T2Space X] [ConnectedSpace X]
    [DistribMulAction (Multiplicative (Fin d → ℤ)) X]
    [ContinuousConstSMul (Multiplicative (Fin d → ℤ)) X]
    (hmix : IsAddMixing (Multiplicative (Fin d → ℤ)) X)
    (hdcc : HasAddAlgebraicDCC (Multiplicative (Fin d → ℤ)) X)
    (hent : HasFiniteTopologicalEntropy d X) :
    IsSurjunctive (Multiplicative (Fin d → ℤ)) X := fun _ hcont hequiv hinj ↦
  hdcc.surjective_affine_of_injective
    (isAddGroupAffineMap_zd_of_connected_addMixing_finiteEntropy d X hmix hent hcont hequiv)
    hequiv hinj

end BhattacharyaWardAffineRigidity

end Dynamics
