module

public import PaperLib.Analysis.LocallyConvex.HomogeneousPolynomial
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# Gâteaux, Fréchet, and Bounded Holomorphy on Locally Convex Spaces

This module formalizes complex differentiability and holomorphy for mappings between topological
and locally convex vector spaces without requiring normability of the domain or codomain:

* Topological-vector-space one-variable and directional derivatives `LocallyConvex.HasTVSDerivAt`
  and `LocallyConvex.HasTVSLineDerivAt`, their uniqueness in Hausdorff spaces, compatibility with
  continuous linear maps, and equivalence with `HasDerivAt` for normed codomains.
* Weak / scalar-functional Gâteaux differentiability `LocallyConvex.IsLCGateauxDiffAt` and Gâteaux
  holomorphy `LocallyConvex.IsLCGateauxHolomorphicOn` on open domains $U \subseteq V$, characterized
  via complex differentiability of $z \mapsto \varphi(f(v_0 + z \cdot v))$ at $0$ for every
  direction $v \in V$ and continuous linear functional $\varphi \in W'$.
* Fréchet differentiability `LocallyConvex.IsLCFrechetDiffAt` and Fréchet holomorphy
  `LocallyConvex.IsLCFrechetHolomorphicOn` as Gâteaux holomorphy combined with continuity.
* Von Neumann bounded mappings `LocallyConvex.IsVonNBoundedMapOn` and bounded Fréchet holomorphic
  mappings `LocallyConvex.IsBoundedLCFrechetHolomorphicOn`, together with vector-space submodule
  structures, stability under compositions, proof that every $n$-homogeneous polynomial is Gâteaux
  holomorphic, and equivalence with `DifferentiableOn ℂ` on open subsets of $\mathbb{C}$.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped Pointwise

namespace LocallyConvex

/-! ### 1. Topological-vector-space complex and directional derivatives -/

section TVSDeriv

variable {𝕜 F F' : Type*} [NontriviallyNormedField 𝕜]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
  [AddCommGroup F'] [Module 𝕜 F'] [TopologicalSpace F']

/-- One-variable topological-vector-space derivative of $g : \mathbb{K} \to F$ at $z_0$:
$t^{-1} \cdot (g(z_0 + t) - g(z_0)) \to g'$ as $t \to 0$ with $t \neq 0$. -/
def HasTVSDerivAt (g : 𝕜 → F) (g' : F) (z₀ : 𝕜) : Prop :=
  Tendsto (fun t : 𝕜 ↦ t⁻¹ • (g (z₀ + t) - g z₀)) (𝓝[≠] 0) (𝓝 g')

theorem hasTVSDerivAt_def (g : 𝕜 → F) (g' : F) (z₀ : 𝕜) :
    HasTVSDerivAt g g' z₀ =
      Tendsto (fun t : 𝕜 ↦ t⁻¹ • (g (z₀ + t) - g z₀)) (𝓝[≠] 0) (𝓝 g') := by
  rfl

theorem hasTVSDerivAt_iff {g : 𝕜 → F} {g' : F} {z₀ : 𝕜} :
    HasTVSDerivAt g g' z₀ ↔
      Tendsto (fun t : 𝕜 ↦ t⁻¹ • (g (z₀ + t) - g z₀)) (𝓝[≠] 0) (𝓝 g') :=
  Iff.rfl

/-- Uniqueness of the TVS derivative in any Hausdorff topological vector space. -/
theorem HasTVSDerivAt.unique [T2Space F] {g : 𝕜 → F} {g₁ g₂ : F} {z₀ : 𝕜}
    (h₁ : HasTVSDerivAt g g₁ z₀) (h₂ : HasTVSDerivAt g g₂ z₀) :
    g₁ = g₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Constant maps have zero TVS derivative everywhere. -/
theorem hasTVSDerivAt_const (c : F) (z₀ : 𝕜) :
    HasTVSDerivAt (fun _ : 𝕜 ↦ c) 0 z₀ := by
  simpa [HasTVSDerivAt] using (tendsto_const_nhds (x := (0 : F)))

/-- Addition of TVS-differentiable maps. -/
theorem HasTVSDerivAt.add [ContinuousAdd F] {g₁ g₂ : 𝕜 → F} {g₁' g₂' : F} {z₀ : 𝕜}
    (h₁ : HasTVSDerivAt g₁ g₁' z₀) (h₂ : HasTVSDerivAt g₂ g₂' z₀) :
    HasTVSDerivAt (fun z ↦ g₁ z + g₂ z) (g₁' + g₂') z₀ := by
  have heq :
      (fun t : 𝕜 ↦ t⁻¹ • ((g₁ (z₀ + t) + g₂ (z₀ + t)) - (g₁ z₀ + g₂ z₀))) =
        fun t : 𝕜 ↦ t⁻¹ • (g₁ (z₀ + t) - g₁ z₀) + t⁻¹ • (g₂ (z₀ + t) - g₂ z₀) := by
    ext t
    rw [add_sub_add_comm, smul_add]
  rw [HasTVSDerivAt, heq]
  exact Filter.Tendsto.add h₁ h₂

/-- Negation of a TVS-differentiable map. -/
theorem HasTVSDerivAt.neg [ContinuousNeg F] {g : 𝕜 → F} {g' : F} {z₀ : 𝕜}
    (h : HasTVSDerivAt g g' z₀) :
    HasTVSDerivAt (fun z ↦ -g z) (-g') z₀ := by
  have heq :
      (fun t : 𝕜 ↦ t⁻¹ • (-g (z₀ + t) - -g z₀)) =
        fun t : 𝕜 ↦ -(t⁻¹ • (g (z₀ + t) - g z₀)) := by
    ext t
    have hsub : -g (z₀ + t) - -g z₀ = -(g (z₀ + t) - g z₀) := by abel
    rw [hsub, smul_neg]
  rw [HasTVSDerivAt, heq]
  exact Filter.Tendsto.neg h

/-- Subtraction of TVS-differentiable maps. -/
theorem HasTVSDerivAt.sub [IsTopologicalAddGroup F] {g₁ g₂ : 𝕜 → F} {g₁' g₂' : F} {z₀ : 𝕜}
    (h₁ : HasTVSDerivAt g₁ g₁' z₀) (h₂ : HasTVSDerivAt g₂ g₂' z₀) :
    HasTVSDerivAt (fun z ↦ g₁ z - g₂ z) (g₁' - g₂') z₀ := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- Scalar multiple of a TVS-differentiable map. -/
theorem HasTVSDerivAt.const_smul [ContinuousConstSMul 𝕜 F] (c : 𝕜)
    {g : 𝕜 → F} {g' : F} {z₀ : 𝕜} (h : HasTVSDerivAt g g' z₀) :
    HasTVSDerivAt (fun z ↦ c • g z) (c • g') z₀ := by
  have heq :
      (fun t : 𝕜 ↦ t⁻¹ • (c • g (z₀ + t) - c • g z₀)) =
        fun t : 𝕜 ↦ c • (t⁻¹ • (g (z₀ + t) - g z₀)) := by
    ext t
    rw [← smul_sub, smul_comm]
  rw [HasTVSDerivAt, heq]
  exact Filter.Tendsto.const_smul h c

/-- Post-composition of a TVS-differentiable map with a continuous linear operator. -/
theorem HasTVSDerivAt.continuousLinearMap_comp (T : F →L[𝕜] F')
    {g : 𝕜 → F} {g' : F} {z₀ : 𝕜} (h : HasTVSDerivAt g g' z₀) :
    HasTVSDerivAt (fun z ↦ T (g z)) (T g') z₀ := by
  have heq :
      (fun t : 𝕜 ↦ t⁻¹ • (T (g (z₀ + t)) - T (g z₀))) =
        fun t : 𝕜 ↦ T (t⁻¹ • (g (z₀ + t) - g z₀)) := by
    ext t
    simp
  rw [HasTVSDerivAt, heq]
  exact (T.continuous.tendsto g').comp h

/-- For a normed codomain $E$, `HasTVSDerivAt` coincides with Mathlib's `HasDerivAt`. -/
theorem hasTVSDerivAt_iff_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {g : 𝕜 → E} {g' : E} {z₀ : 𝕜} :
    HasTVSDerivAt g g' z₀ ↔ HasDerivAt g g' z₀ :=
  hasDerivAt_iff_tendsto_slope_zero.symm

end TVSDeriv

/-- Directional (line) derivative of $f : V \to F$ at $x$ along $v$ in a topological vector
space. -/
def HasTVSLineDerivAt (𝕜 : Type*) {V F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    (f : V → F) (f' : F) (x v : V) : Prop :=
  HasTVSDerivAt (fun t : 𝕜 ↦ f (x + t • v)) f' 0

theorem hasTVSLineDerivAt_def (𝕜 : Type*) {V F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    (f : V → F) (f' : F) (x v : V) :
    HasTVSLineDerivAt 𝕜 f f' x v = HasTVSDerivAt (fun t : 𝕜 ↦ f (x + t • v)) f' 0 := by
  rfl

/-! ### 2. Locally convex Gâteaux differentiability and holomorphy -/

section Gateaux

variable {V W W' : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  [AddCommGroup W'] [Module ℂ W'] [TopologicalSpace W']

/-- Scalar-functional Gâteaux differentiability of $f : V \to W$ at $v_0 \in V$: for every
direction $v \in V$ and continuous linear functional $\varphi \in W'$, the complex slice
$z \mapsto \varphi(f(v_0 + z \cdot v))$ is holomorphic at $z = 0$. -/
def IsLCGateauxDiffAt (f : V → W) (v₀ : V) : Prop :=
  ∀ (v : V) (φ : StrongDual ℂ W), DifferentiableAt ℂ (fun z : ℂ ↦ φ (f (v₀ + z • v))) 0

theorem isLCGateauxDiffAt_def (f : V → W) (v₀ : V) :
    IsLCGateauxDiffAt f v₀ =
      ∀ (v : V) (φ : StrongDual ℂ W), DifferentiableAt ℂ (fun z : ℂ ↦ φ (f (v₀ + z • v))) 0 := by
  rfl

theorem isLCGateauxDiffAt_iff {f : V → W} {v₀ : V} :
    IsLCGateauxDiffAt f v₀ ↔
      ∀ (v : V) (φ : StrongDual ℂ W), DifferentiableAt ℂ (fun z : ℂ ↦ φ (f (v₀ + z • v))) 0 :=
  Iff.rfl

/-- Existence of a TVS directional derivative in every direction implies scalar-functional Gâteaux
differentiability. -/
theorem IsLCGateauxDiffAt.of_forall_hasTVSLineDerivAt {f : V → W} {v₀ : V}
    (h : ∀ v : V, ∃ w : W, HasTVSLineDerivAt ℂ f w v₀ v) :
    IsLCGateauxDiffAt f v₀ := by
  intro v φ
  rcases h v with ⟨w, hw⟩
  have hφ : HasTVSDerivAt (fun z : ℂ ↦ φ (f (v₀ + z • v))) (φ w) 0 := by
    simpa [zero_add] using hw.continuousLinearMap_comp φ
  exact (hasTVSDerivAt_iff_hasDerivAt.mp hφ).differentiableAt

theorem isLCGateauxDiffAt_const (c : W) (v₀ : V) :
    IsLCGateauxDiffAt (fun _ : V ↦ c) v₀ := by
  intro _ φ
  exact differentiableAt_const (φ c)

theorem IsLCGateauxDiffAt.add {f g : V → W} {v₀ : V}
    (hf : IsLCGateauxDiffAt f v₀) (hg : IsLCGateauxDiffAt g v₀) :
    IsLCGateauxDiffAt (f + g) v₀ := by
  intro v φ
  simpa [Pi.add_apply, map_add] using (hf v φ).fun_add (hg v φ)

theorem IsLCGateauxDiffAt.neg {f : V → W} {v₀ : V}
    (hf : IsLCGateauxDiffAt f v₀) :
    IsLCGateauxDiffAt (-f) v₀ := by
  intro v φ
  simpa [Pi.neg_apply, map_neg] using (hf v φ).fun_neg

theorem IsLCGateauxDiffAt.sub {f g : V → W} {v₀ : V}
    (hf : IsLCGateauxDiffAt f v₀) (hg : IsLCGateauxDiffAt g v₀) :
    IsLCGateauxDiffAt (f - g) v₀ := by
  intro v φ
  simpa [Pi.sub_apply, map_sub] using (hf v φ).fun_sub (hg v φ)

theorem IsLCGateauxDiffAt.smul (c : ℂ) {f : V → W} {v₀ : V}
    (hf : IsLCGateauxDiffAt f v₀) :
    IsLCGateauxDiffAt (c • f) v₀ := by
  intro v φ
  simpa [Pi.smul_apply, map_smul, smul_eq_mul] using (hf v φ).const_mul c

theorem IsLCGateauxDiffAt.continuousLinearMap_comp (T : W →L[ℂ] W')
    {f : V → W} {v₀ : V} (hf : IsLCGateauxDiffAt f v₀) :
    IsLCGateauxDiffAt (fun x ↦ T (f x)) v₀ := by
  intro v ψ
  exact hf v (ψ.comp T)

theorem IsLCGateauxDiffAt.comp_linearMap {V₁ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    {f : V → W} {v₀ : V₁} (L : V₁ →ₗ[ℂ] V) (hf : IsLCGateauxDiffAt f (L v₀)) :
    IsLCGateauxDiffAt (fun x ↦ f (L x)) v₀ := by
  intro v φ
  simpa [map_add, map_smul] using hf (L v) φ

/-- Every algebraic $n$-homogeneous polynomial $P : V \to W$ is Gâteaux differentiable at every
point $v_0 \in V$. -/
theorem IsHomogeneousPoly.isLCGateauxDiffAt {n : ℕ} {P : V → W}
    (hP : IsHomogeneousPoly ℂ n P) (v₀ : V) :
    IsLCGateauxDiffAt P v₀ := by
  rcases hP with ⟨L, rfl⟩
  intro v φ
  let Lφ : MultilinearMap (RingHom.id ℂ) (fun _ : Fin n ↦ V) ℂ :=
    φ.toLinearMap.compMultilinearMap L
  have hPφ : IsHomogeneousPoly ℂ n (evalDiag Lφ) := isHomogeneousPoly_evalDiag Lφ
  have hexp : ∀ z : ℂ,
      φ (evalDiag L (v₀ + z • v)) =
        ∑ k ∈ Finset.range (n + 1),
          (Nat.choose n k : ℂ) * z ^ (n - k) *
            hPφ.inducingSymm (splitBlockTuple n k v₀ v) := by
    intro z
    have hval : φ (evalDiag L (v₀ + z • v)) = evalDiag Lφ (v₀ + z • v) := rfl
    rw [hval, hPφ.apply_add_eq_sum_choose v₀ (z • v)]
    refine Finset.sum_congr rfl ?_
    intro k hk_mem
    have hk : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
    let cFactor : Fin n → ℂ := fun i ↦ if (i : ℕ) < k then 1 else z
    have htuple :
        splitBlockTuple n k v₀ (z • v) = fun i ↦ cFactor i • splitBlockTuple n k v₀ v i := by
      ext i
      by_cases hi : (i : ℕ) < k <;> simp [cFactor, splitBlockTuple_apply, hi]
    have hprod : (∏ i : Fin n, cFactor i) = z ^ (n - k) := by
      classical
      have hsplit := Finset.prod_ite (s := (Finset.univ : Finset (Fin n)))
        (p := fun i : Fin n ↦ (i : ℕ) < k) (f := fun _ ↦ (1 : ℂ)) (g := fun _ ↦ z)
      have hlt_card : (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k)).card = k := by
        have hbij :
            (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k)).card =
              (Finset.range k).card := by
          refine Finset.card_bij (fun (i : Fin n) _ ↦ (i : ℕ)) ?_ ?_ ?_
          · intro i hi
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          · intro i₁ _ i₂ _ h
            exact Fin.ext h
          · intro m hm
            rw [Finset.mem_range] at hm
            exact ⟨⟨m, lt_of_lt_of_le hm hk⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
        simpa using hbij
      have hcompl := (Finset.univ : Finset (Fin n)).card_filter_add_card_filter_not
        (fun i : Fin n ↦ (i : ℕ) < k)
      rw [hlt_card, Finset.card_univ, Fintype.card_fin] at hcompl
      have hcard_ge :
          (Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < k)).card = n - k := by
        omega
      dsimp [cFactor]
      rw [hsplit, Finset.prod_const_one, one_mul, Finset.prod_const, hcard_ge]
    rw [htuple, hPφ.inducingSymm.map_smul_univ]
    simp_rw [RingHom.id_apply]
    rw [hprod, smul_eq_mul, smul_eq_mul, mul_assoc]
  have hdiff :
      DifferentiableAt ℂ
        (fun z : ℂ ↦
          ∑ k ∈ Finset.range (n + 1),
            (Nat.choose n k : ℂ) * z ^ (n - k) *
              hPφ.inducingSymm (splitBlockTuple n k v₀ v)) 0 := by
    refine DifferentiableAt.fun_sum fun k _ ↦ ?_
    exact (((differentiableAt_id.pow (n - k)).const_mul (Nat.choose n k : ℂ)).mul_const _)
  simpa [funext hexp] using hdiff

variable [TopologicalSpace V]

/-- Scalar-functional Gâteaux holomorphy of $f : V \to W$ on an open subset $U \subseteq V$. -/
def IsLCGateauxHolomorphicOn (f : V → W) (U : Set V) : Prop :=
  IsOpen U ∧ ∀ v₀ ∈ U, IsLCGateauxDiffAt f v₀

theorem isLCGateauxHolomorphicOn_def (f : V → W) (U : Set V) :
    IsLCGateauxHolomorphicOn f U = (IsOpen U ∧ ∀ v₀ ∈ U, IsLCGateauxDiffAt f v₀) := by
  rfl

theorem isLCGateauxHolomorphicOn_iff {f : V → W} {U : Set V} :
    IsLCGateauxHolomorphicOn f U ↔ IsOpen U ∧ ∀ v₀ ∈ U, IsLCGateauxDiffAt f v₀ :=
  Iff.rfl

theorem IsLCGateauxHolomorphicOn.isOpen {f : V → W} {U : Set V}
    (hf : IsLCGateauxHolomorphicOn f U) : IsOpen U :=
  hf.1

theorem IsLCGateauxHolomorphicOn.gateauxDiffAt {f : V → W} {U : Set V}
    (hf : IsLCGateauxHolomorphicOn f U) {v₀ : V} (hv₀ : v₀ ∈ U) :
    IsLCGateauxDiffAt f v₀ :=
  hf.2 v₀ hv₀

theorem IsLCGateauxHolomorphicOn.mono {f : V → W} {U₁ U₂ : Set V}
    (hf : IsLCGateauxHolomorphicOn f U₂) (hU₁ : IsOpen U₁) (hsub : U₁ ⊆ U₂) :
    IsLCGateauxHolomorphicOn f U₁ :=
  ⟨hU₁, fun v₀ hv₀ ↦ hf.2 v₀ (hsub hv₀)⟩

theorem IsLCGateauxHolomorphicOn.congr [ContinuousAdd V] [ContinuousSMul ℂ V]
    {f₁ f₂ : V → W} {U : Set V}
    (hf : IsLCGateauxHolomorphicOn f₁ U) (heq : EqOn f₁ f₂ U) :
    IsLCGateauxHolomorphicOn f₂ U := by
  refine ⟨hf.1, fun v₀ hv₀ v φ ↦ ?_⟩
  have hcont : Continuous fun z : ℂ ↦ v₀ + z • v :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hmem : ∀ᶠ z : ℂ in 𝓝 0, v₀ + z • v ∈ U :=
    hcont.continuousAt.preimage_mem_nhds (hf.1.mem_nhds (by simpa using hv₀))
  have hev : (fun z : ℂ ↦ φ (f₁ (v₀ + z • v))) =ᶠ[𝓝 0] fun z : ℂ ↦ φ (f₂ (v₀ + z • v)) :=
    hmem.mono fun z hz ↦ congr_arg φ (heq hz)
  exact (hf.2 v₀ hv₀ v φ).congr_of_eventuallyEq hev.symm

theorem isLCGateauxHolomorphicOn_const {U : Set V} (hU : IsOpen U) (c : W) :
    IsLCGateauxHolomorphicOn (fun _ : V ↦ c) U :=
  ⟨hU, fun v₀ _ ↦ isLCGateauxDiffAt_const c v₀⟩

theorem IsLCGateauxHolomorphicOn.add {f g : V → W} {U : Set V}
    (hf : IsLCGateauxHolomorphicOn f U) (hg : IsLCGateauxHolomorphicOn g U) :
    IsLCGateauxHolomorphicOn (f + g) U :=
  ⟨hf.1, fun v₀ hv₀ ↦ (hf.2 v₀ hv₀).add (hg.2 v₀ hv₀)⟩

theorem IsLCGateauxHolomorphicOn.neg {f : V → W} {U : Set V}
    (hf : IsLCGateauxHolomorphicOn f U) :
    IsLCGateauxHolomorphicOn (-f) U :=
  ⟨hf.1, fun v₀ hv₀ ↦ (hf.2 v₀ hv₀).neg⟩

theorem IsLCGateauxHolomorphicOn.sub {f g : V → W} {U : Set V}
    (hf : IsLCGateauxHolomorphicOn f U) (hg : IsLCGateauxHolomorphicOn g U) :
    IsLCGateauxHolomorphicOn (f - g) U :=
  ⟨hf.1, fun v₀ hv₀ ↦ (hf.2 v₀ hv₀).sub (hg.2 v₀ hv₀)⟩

theorem IsLCGateauxHolomorphicOn.smul (c : ℂ) {f : V → W} {U : Set V}
    (hf : IsLCGateauxHolomorphicOn f U) :
    IsLCGateauxHolomorphicOn (c • f) U :=
  ⟨hf.1, fun v₀ hv₀ ↦ (hf.2 v₀ hv₀).smul c⟩

theorem IsLCGateauxHolomorphicOn.continuousLinearMap_comp (T : W →L[ℂ] W')
    {f : V → W} {U : Set V} (hf : IsLCGateauxHolomorphicOn f U) :
    IsLCGateauxHolomorphicOn (fun x ↦ T (f x)) U :=
  ⟨hf.1, fun v₀ hv₀ ↦ (hf.2 v₀ hv₀).continuousLinearMap_comp T⟩

/-- Every $n$-homogeneous polynomial $P : V \to W$ is Gâteaux holomorphic on every open set
$U \subseteq V$. -/
theorem IsHomogeneousPoly.isLCGateauxHolomorphicOn {n : ℕ} {P : V → W}
    (hP : IsHomogeneousPoly ℂ n P) {U : Set V} (hU : IsOpen U) :
    IsLCGateauxHolomorphicOn P U :=
  ⟨hU, fun v₀ _ ↦ hP.isLCGateauxDiffAt v₀⟩

end Gateaux

/-- The $\mathbb{C}$-submodule of Gâteaux holomorphic functions $V \to W$ on an open set
$U \subseteq V$. -/
def lcGateauxHolomorphicSubmodule {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {U : Set V} (hU : IsOpen U) (W : Type*)
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] :
    Submodule ℂ (V → W) where
  carrier := {f : V → W | IsLCGateauxHolomorphicOn f U}
  zero_mem' := isLCGateauxHolomorphicOn_const hU 0
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

@[simp]
theorem mem_lcGateauxHolomorphicSubmodule_iff {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    {U : Set V} (hU : IsOpen U) {f : V → W} :
    f ∈ lcGateauxHolomorphicSubmodule hU W ↔ IsLCGateauxHolomorphicOn f U :=
  Iff.rfl

/-! ### 3. Locally convex Fréchet holomorphy and bounded Fréchet holomorphy -/

section FrechetAndBounded

variable {V W W' : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
  [AddCommGroup W'] [Module ℂ W'] [TopologicalSpace W']

/-- Fréchet differentiability of $f : V \to W$ at $v_0 \in V$: Gâteaux differentiability at $v_0$
together with continuity at $v_0$. -/
def IsLCFrechetDiffAt (f : V → W) (v₀ : V) : Prop :=
  IsLCGateauxDiffAt f v₀ ∧ ContinuousAt f v₀

theorem isLCFrechetDiffAt_def (f : V → W) (v₀ : V) :
    IsLCFrechetDiffAt f v₀ = (IsLCGateauxDiffAt f v₀ ∧ ContinuousAt f v₀) := by
  rfl

/-- Fréchet holomorphy of $f : V \to W$ on an open subset $U \subseteq V$:
$\mathcal{H}(U, W) = \mathcal{H}_G(U, W) \cap C(U, W)$. -/
def IsLCFrechetHolomorphicOn (f : V → W) (U : Set V) : Prop :=
  IsLCGateauxHolomorphicOn f U ∧ ContinuousOn f U

theorem isLCFrechetHolomorphicOn_def (f : V → W) (U : Set V) :
    IsLCFrechetHolomorphicOn f U = (IsLCGateauxHolomorphicOn f U ∧ ContinuousOn f U) := by
  rfl

theorem isLCFrechetHolomorphicOn_iff {f : V → W} {U : Set V} :
    IsLCFrechetHolomorphicOn f U ↔ IsLCGateauxHolomorphicOn f U ∧ ContinuousOn f U :=
  Iff.rfl

theorem IsLCFrechetHolomorphicOn.isOpen {f : V → W} {U : Set V}
    (hf : IsLCFrechetHolomorphicOn f U) : IsOpen U :=
  hf.1.isOpen

theorem IsLCFrechetHolomorphicOn.isLCGateauxHolomorphicOn {f : V → W} {U : Set V}
    (hf : IsLCFrechetHolomorphicOn f U) : IsLCGateauxHolomorphicOn f U :=
  hf.1

theorem IsLCFrechetHolomorphicOn.continuousOn {f : V → W} {U : Set V}
    (hf : IsLCFrechetHolomorphicOn f U) : ContinuousOn f U :=
  hf.2

theorem IsLCFrechetHolomorphicOn.frechetDiffAt {f : V → W} {U : Set V}
    (hf : IsLCFrechetHolomorphicOn f U) {v₀ : V} (hv₀ : v₀ ∈ U) :
    IsLCFrechetDiffAt f v₀ :=
  ⟨hf.1.gateauxDiffAt hv₀, hf.2.continuousAt (hf.1.isOpen.mem_nhds hv₀)⟩

theorem IsLCFrechetHolomorphicOn.mono {f : V → W} {U₁ U₂ : Set V}
    (hf : IsLCFrechetHolomorphicOn f U₂) (hU₁ : IsOpen U₁) (hsub : U₁ ⊆ U₂) :
    IsLCFrechetHolomorphicOn f U₁ :=
  ⟨hf.1.mono hU₁ hsub, hf.2.mono hsub⟩

theorem isLCFrechetHolomorphicOn_const {U : Set V} (hU : IsOpen U) (c : W) :
    IsLCFrechetHolomorphicOn (fun _ : V ↦ c) U :=
  ⟨isLCGateauxHolomorphicOn_const hU c, continuousOn_const⟩

theorem IsLCFrechetHolomorphicOn.add [ContinuousAdd W] {f g : V → W} {U : Set V}
    (hf : IsLCFrechetHolomorphicOn f U) (hg : IsLCFrechetHolomorphicOn g U) :
    IsLCFrechetHolomorphicOn (f + g) U :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

theorem IsLCFrechetHolomorphicOn.neg [ContinuousNeg W] {f : V → W} {U : Set V}
    (hf : IsLCFrechetHolomorphicOn f U) :
    IsLCFrechetHolomorphicOn (-f) U :=
  ⟨hf.1.neg, hf.2.neg⟩

theorem IsLCFrechetHolomorphicOn.sub [IsTopologicalAddGroup W] {f g : V → W} {U : Set V}
    (hf : IsLCFrechetHolomorphicOn f U) (hg : IsLCFrechetHolomorphicOn g U) :
    IsLCFrechetHolomorphicOn (f - g) U :=
  ⟨hf.1.sub hg.1, hf.2.sub hg.2⟩

theorem IsLCFrechetHolomorphicOn.smul [ContinuousConstSMul ℂ W] (c : ℂ) {f : V → W} {U : Set V}
    (hf : IsLCFrechetHolomorphicOn f U) :
    IsLCFrechetHolomorphicOn (c • f) U :=
  ⟨hf.1.smul c, hf.2.const_smul c⟩

theorem IsLCFrechetHolomorphicOn.continuousLinearMap_comp (T : W →L[ℂ] W')
    {f : V → W} {U : Set V} (hf : IsLCFrechetHolomorphicOn f U) :
    IsLCFrechetHolomorphicOn (fun x ↦ T (f x)) U :=
  ⟨hf.1.continuousLinearMap_comp T, T.continuous.comp_continuousOn hf.2⟩

theorem IsLCFrechetHolomorphicOn.comp_continuousLinearMap {V₁ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [TopologicalSpace V₁]
    (L : V₁ →L[ℂ] V) {f : V → W} {U₁ : Set V₁} {U : Set V}
    (hf : IsLCFrechetHolomorphicOn f U) (hU₁ : IsOpen U₁) (hmaps : MapsTo L U₁ U) :
    IsLCFrechetHolomorphicOn (fun x ↦ f (L x)) U₁ :=
  ⟨⟨hU₁, fun _ hv₀ ↦ (hf.1.gateauxDiffAt (hmaps hv₀)).comp_linearMap L.toLinearMap⟩,
    hf.2.comp L.continuous.continuousOn hmaps⟩

/-- Pointwise multiplication of scalar-valued Fréchet holomorphic functions on $U \subseteq V$
is Fréchet holomorphic. -/
theorem IsLCFrechetHolomorphicOn.mul {f g : V → ℂ} {U : Set V}
    (hf : IsLCFrechetHolomorphicOn f U) (hg : IsLCFrechetHolomorphicOn g U) :
    IsLCFrechetHolomorphicOn (fun x ↦ f x * g x) U := by
  refine ⟨⟨hf.1.1, fun v₀ hv₀ v φ ↦ ?_⟩, hf.2.mul hg.2⟩
  let idDual : StrongDual ℂ ℂ := ContinuousLinearMap.id ℂ ℂ
  have hf₀ : DifferentiableAt ℂ (fun z : ℂ ↦ f (v₀ + z • v)) 0 := hf.1.2 v₀ hv₀ v idDual
  have hg₀ : DifferentiableAt ℂ (fun z : ℂ ↦ g (v₀ + z • v)) 0 := hg.1.2 v₀ hv₀ v idDual
  have hmul : DifferentiableAt ℂ (fun z : ℂ ↦ f (v₀ + z • v) * g (v₀ + z • v)) 0 := hf₀.mul hg₀
  exact φ.differentiableAt.comp 0 hmul

/-- Every continuous $n$-homogeneous polynomial $P : V \to W$ is Fréchet holomorphic on every open
subset $U \subseteq V$. -/
theorem IsContinuousHomogeneousPoly.isLCFrechetHolomorphicOn {n : ℕ} {P : V → W}
    (hP : IsContinuousHomogeneousPoly ℂ n P) {U : Set V} (hU : IsOpen U) :
    IsLCFrechetHolomorphicOn P U :=
  ⟨hP.1.isLCGateauxHolomorphicOn hU, hP.2.continuousOn⟩

/-- Every continuous linear map $L : V \to_L W$ is Fréchet holomorphic on every open subset
$U \subseteq V$. -/
theorem isLCFrechetHolomorphicOn_continuousLinearMap (L : V →L[ℂ] W) {U : Set V} (hU : IsOpen U) :
    IsLCFrechetHolomorphicOn L U :=
  (isContinuousHomogeneousPoly_one_of_continuousLinearMap L).isLCFrechetHolomorphicOn hU

/-- Between normed $\mathbb{C}$-vector spaces, every `DifferentiableOn ℂ` map on an open set $U$ is
Fréchet holomorphic in the locally convex sense. -/
theorem isLCFrechetHolomorphicOn_of_differentiableOn {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    {f : E₁ → E₂} {U : Set E₁} (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) :
    IsLCFrechetHolomorphicOn f U := by
  refine ⟨⟨hU, fun v₀ hv₀ v φ ↦ ?_⟩, hf.continuousOn⟩
  have hline : DifferentiableAt ℂ (fun z : ℂ ↦ v₀ + z • v) 0 :=
    (differentiableAt_const v₀).add (differentiableAt_id.smul_const v)
  have hf_at : DifferentiableAt ℂ f (v₀ + (0 : ℂ) • v) := by
    simpa using hf.differentiableAt (hU.mem_nhds hv₀)
  exact φ.differentiableAt.comp 0 (hf_at.comp 0 hline)

/-- On an open subset $U \subseteq \mathbb{C}$, scalar-functional Gâteaux holomorphy of
$f : \mathbb{C} \to \mathbb{C}$ is equivalent to standard complex differentiability
`DifferentiableOn ℂ f U`. -/
theorem isLCGateauxHolomorphicOn_complex_iff {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) :
    IsLCGateauxHolomorphicOn f U ↔ DifferentiableOn ℂ f U := by
  refine ⟨fun hf z₀ hz₀ ↦ ?_,
    fun hf ↦ (isLCFrechetHolomorphicOn_of_differentiableOn hf hU).1⟩
  have hslice : DifferentiableAt ℂ (fun z : ℂ ↦ f (z₀ + z)) (z₀ - z₀) := by
    simpa [sub_self] using hf.2 z₀ hz₀ 1 (ContinuousLinearMap.id ℂ ℂ)
  have hsub : DifferentiableAt ℂ (fun w : ℂ ↦ w - z₀) z₀ :=
    differentiableAt_id.fun_sub (differentiableAt_const z₀)
  have hcomp : DifferentiableAt ℂ ((fun z : ℂ ↦ f (z₀ + z)) ∘ fun w : ℂ ↦ w - z₀) z₀ :=
    DifferentiableAt.comp (f := fun w : ℂ ↦ w - z₀) z₀ hslice hsub
  have heq : ((fun z : ℂ ↦ f (z₀ + z)) ∘ fun w : ℂ ↦ w - z₀) = f := by
    ext w
    simp [Function.comp, add_sub_cancel]
  rw [heq] at hcomp
  exact hcomp.differentiableWithinAt

/-- On an open subset $U \subseteq \mathbb{C}$, locally convex Fréchet holomorphy of
$f : \mathbb{C} \to \mathbb{C}$ coincides with `DifferentiableOn ℂ f U`. -/
theorem isLCFrechetHolomorphicOn_complex_iff {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) :
    IsLCFrechetHolomorphicOn f U ↔ DifferentiableOn ℂ f U :=
  ⟨fun hf ↦ (isLCGateauxHolomorphicOn_complex_iff hU).mp hf.1,
    fun hf ↦ isLCFrechetHolomorphicOn_of_differentiableOn hf hU⟩

end FrechetAndBounded

/-- A mapping $f : V \to W$ is bounded on $U \subseteq V$ if it maps every von Neumann bounded
subset $B \subseteq U$ to a von Neumann bounded subset $f(B) \subseteq W$. -/
def IsVonNBoundedMapOn (𝕜 : Type*) {V W : Type*} [SeminormedRing 𝕜]
    [SMul 𝕜 V] [Zero V] [TopologicalSpace V]
    [SMul 𝕜 W] [Zero W] [TopologicalSpace W]
    (f : V → W) (U : Set V) : Prop :=
  ∀ B : Set V, B ⊆ U → Bornology.IsVonNBounded 𝕜 B → Bornology.IsVonNBounded 𝕜 (f '' B)

theorem isVonNBoundedMapOn_def (𝕜 : Type*) {V W : Type*} [SeminormedRing 𝕜]
    [SMul 𝕜 V] [Zero V] [TopologicalSpace V]
    [SMul 𝕜 W] [Zero W] [TopologicalSpace W]
    (f : V → W) (U : Set V) :
    IsVonNBoundedMapOn 𝕜 f U =
      ∀ B : Set V, B ⊆ U → Bornology.IsVonNBounded 𝕜 B → Bornology.IsVonNBounded 𝕜 (f '' B) := by
  rfl

theorem isVonNBoundedMapOn_const {𝕜 V W : Type*} [NormedField 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
    [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W] [ContinuousSMul 𝕜 W]
    (c : W) (U : Set V) :
    IsVonNBoundedMapOn 𝕜 (fun _ : V ↦ c) U := by
  intro B _ _
  have hsub : (fun _ : V ↦ c) '' B ⊆ ({c} : Set W) := by
    rintro _ ⟨_, _, rfl⟩
    exact Set.mem_singleton c
  exact Bornology.IsVonNBounded.subset hsub (Set.finite_singleton c).isVonNBounded

theorem IsVonNBoundedMapOn.add {𝕜 V W : Type*} [SeminormedRing 𝕜]
    [SMul 𝕜 V] [Zero V] [TopologicalSpace V]
    [AddZeroClass W] [DistribSMul 𝕜 W] [TopologicalSpace W] [ContinuousAdd W]
    {f g : V → W} {U : Set V}
    (hf : IsVonNBoundedMapOn 𝕜 f U) (hg : IsVonNBoundedMapOn 𝕜 g U) :
    IsVonNBoundedMapOn 𝕜 (f + g) U := by
  intro B hBU hB
  have hsub : (f + g) '' B ⊆ f '' B + g '' B := by
    rintro _ ⟨x, hx, rfl⟩
    exact Set.mem_add.mpr ⟨f x, ⟨x, hx, rfl⟩, g x, ⟨x, hx, rfl⟩, rfl⟩
  exact ((hf B hBU hB).add (hg B hBU hB)).subset hsub

theorem IsVonNBoundedMapOn.smul {𝕜 V W : Type*} [NormedField 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
    [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W] [ContinuousConstSMul 𝕜 W]
    (c : 𝕜) {f : V → W} {U : Set V} (hf : IsVonNBoundedMapOn 𝕜 f U) :
    IsVonNBoundedMapOn 𝕜 (c • f) U := by
  intro B hBU hB
  let sc : W →L[𝕜] W := c • ContinuousLinearMap.id 𝕜 W
  have himg : (c • f) '' B = sc '' (f '' B) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [himg]
  exact (hf B hBU hB).image sc

/-- Every continuous linear map $L : V \to_L W$ is bounded on every subset $U \subseteq V$. -/
theorem isVonNBoundedMapOn_continuousLinearMap {𝕜 V W : Type*} [NormedField 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
    [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W]
    (L : V →L[𝕜] W) (U : Set V) :
    IsVonNBoundedMapOn 𝕜 L U :=
  fun _ _ hB ↦ hB.image L

section BoundedFrechet

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]

/-- Bounded Fréchet holomorphy of $f : V \to W$ on an open subset $U \subseteq V$:
$\mathcal{H}_\beta(U, W) = \mathcal{H}(U, W) \cap \mathcal{B}(U, W)$. -/
def IsBoundedLCFrechetHolomorphicOn (f : V → W) (U : Set V) : Prop :=
  IsLCFrechetHolomorphicOn f U ∧ IsVonNBoundedMapOn ℂ f U

theorem isBoundedLCFrechetHolomorphicOn_def (f : V → W) (U : Set V) :
    IsBoundedLCFrechetHolomorphicOn f U =
      (IsLCFrechetHolomorphicOn f U ∧ IsVonNBoundedMapOn ℂ f U) := by
  rfl

theorem isBoundedLCFrechetHolomorphicOn_iff {f : V → W} {U : Set V} :
    IsBoundedLCFrechetHolomorphicOn f U ↔
      IsLCFrechetHolomorphicOn f U ∧ IsVonNBoundedMapOn ℂ f U :=
  Iff.rfl

theorem isBoundedLCFrechetHolomorphicOn_const [ContinuousSMul ℂ W]
    {U : Set V} (hU : IsOpen U) (c : W) :
    IsBoundedLCFrechetHolomorphicOn (fun _ : V ↦ c) U :=
  ⟨isLCFrechetHolomorphicOn_const hU c, isVonNBoundedMapOn_const c U⟩

theorem IsBoundedLCFrechetHolomorphicOn.add [ContinuousAdd W] {f g : V → W} {U : Set V}
    (hf : IsBoundedLCFrechetHolomorphicOn f U) (hg : IsBoundedLCFrechetHolomorphicOn g U) :
    IsBoundedLCFrechetHolomorphicOn (f + g) U :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

theorem IsBoundedLCFrechetHolomorphicOn.smul [ContinuousConstSMul ℂ W] (c : ℂ)
    {f : V → W} {U : Set V} (hf : IsBoundedLCFrechetHolomorphicOn f U) :
    IsBoundedLCFrechetHolomorphicOn (c • f) U :=
  ⟨hf.1.smul c, hf.2.smul c⟩

/-- Pointwise product of two scalar-valued bounded Fréchet holomorphic functions on $U \subseteq V$
is again bounded Fréchet holomorphic. -/
theorem IsBoundedLCFrechetHolomorphicOn.mul_complex {f g : V → ℂ} {U : Set V}
    (hf : IsBoundedLCFrechetHolomorphicOn f U) (hg : IsBoundedLCFrechetHolomorphicOn g U) :
    IsBoundedLCFrechetHolomorphicOn (fun x ↦ f x * g x) U := by
  refine ⟨IsLCFrechetHolomorphicOn.mul hf.1 hg.1, ?_⟩
  intro B hBU hB
  rw [NormedSpace.isVonNBounded_iff ℂ]
  have hfB : Bornology.IsBounded (f '' B) :=
    (NormedSpace.isVonNBounded_iff ℂ).mp (hf.2 B hBU hB)
  have hgB : Bornology.IsBounded (g '' B) :=
    (NormedSpace.isVonNBounded_iff ℂ).mp (hg.2 B hBU hB)
  rcases hfB.exists_pos_norm_le with ⟨Cf, hCf_pos, hCf⟩
  rcases hgB.exists_pos_norm_le with ⟨Cg, _, hCg⟩
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨Cf * Cg, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_mul]
  exact mul_le_mul (hCf (f x) ⟨x, hx, rfl⟩) (hCg (g x) ⟨x, hx, rfl⟩) (norm_nonneg _) hCf_pos.le

/-- Every continuous linear map $L : V \to_L W$ is bounded Fréchet holomorphic on every open set
$U \subseteq V$. -/
theorem isBoundedLCFrechetHolomorphicOn_continuousLinearMap (L : V →L[ℂ] W)
    {U : Set V} (hU : IsOpen U) :
    IsBoundedLCFrechetHolomorphicOn L U :=
  ⟨isLCFrechetHolomorphicOn_continuousLinearMap L hU, isVonNBoundedMapOn_continuousLinearMap L U⟩

end BoundedFrechet

section HolomorphicSubmodules

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]

/-- The $\mathbb{C}$-submodule of Fréchet holomorphic functions $V \to W$ on an open set
$U \subseteq V$. -/
def lcFrechetHolomorphicSubmodule {U : Set V} (hU : IsOpen U) (W : Type*)
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    [ContinuousAdd W] [ContinuousConstSMul ℂ W] :
    Submodule ℂ (V → W) where
  carrier := {f : V → W | IsLCFrechetHolomorphicOn f U}
  zero_mem' := isLCFrechetHolomorphicOn_const hU 0
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

@[simp]
theorem mem_lcFrechetHolomorphicSubmodule_iff {W : Type*}
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    [ContinuousAdd W] [ContinuousConstSMul ℂ W]
    {U : Set V} (hU : IsOpen U) {f : V → W} :
    f ∈ lcFrechetHolomorphicSubmodule hU W ↔ IsLCFrechetHolomorphicOn f U :=
  Iff.rfl

/-- The $\mathbb{C}$-submodule of bounded Fréchet holomorphic functions $V \to W$ on an open set
$U \subseteq V$. -/
def boundedLCFrechetHolomorphicSubmodule {U : Set V} (hU : IsOpen U) (W : Type*)
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    [ContinuousAdd W] [ContinuousSMul ℂ W] :
    Submodule ℂ (V → W) where
  carrier := {f : V → W | IsBoundedLCFrechetHolomorphicOn f U}
  zero_mem' := isBoundedLCFrechetHolomorphicOn_const hU 0
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

@[simp]
theorem mem_boundedLCFrechetHolomorphicSubmodule_iff {W : Type*}
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W]
    [ContinuousAdd W] [ContinuousSMul ℂ W]
    {U : Set V} (hU : IsOpen U) {f : V → W} :
    f ∈ boundedLCFrechetHolomorphicSubmodule hU W ↔ IsBoundedLCFrechetHolomorphicOn f U :=
  Iff.rfl

end HolomorphicSubmodules

end LocallyConvex
