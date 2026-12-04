/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_1P1.SchwartzBruhatCompact
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Exponentially Decaying Schwartz–Bruhat Space $\mathcal{S}_E(G)$ on Modulated Groups

This module constructs the canonical exponentially decaying Schwartz–Bruhat space
$\mathcal{S}_E(G)$ (`ExpSchwartzModulated M`) on any $\mathbb{R}_{>0}$-modulated locally compact
abelian group `(G, M)` as the locally convex inductive limit (`TauCeti.finalLocallyConvexTopology`)
of the Fréchet spaces $\mathcal{S}_E(\mathbb{T}^d \times \mathbb{R})$ pulled back along continuous
torus homomorphisms $G_1 \to_t \mathbb{T}^d$ in logarithmic coordinates
$G \simeq_t G_1 \times \mathbb{R}$.

## Main declarations

- `ExpSchwartzModulated`, `ExpSchwartzModulated.stepCLM`,
  `ExpSchwartzModulated.instTopologicalSpace`, `ExpSchwartzModulated.instT2Space`:
  the Hausdorff locally convex inductive limit $\mathcal{S}_E(G)$.
- `ExpSchwartzModulated.eq_countable_finalTopology`,
  `ExpSchwartzModulated.webbedSpace_of_secondCountable`: countable LF-space presentation and
  De Wilde webbedness when $G$ is second-countable.
- `ExpSchwartzModulated.equivOfModEq`: canonical independence of $\mathcal{S}_E(G)$ and its
  topology from the choice of continuous homomorphic section $\tau : \mathbb{R}_{>0} \to G$.
- `ExpSchwartzModulated.leftTranslateCLM`, `ExpSchwartzModulated.diffOpCLM`: continuous left
  translation $L_a$ and difference operator $P_\gamma(\phi)(x) = \phi(x) - \phi(\gamma x)$.
- `ExpSchwartzModulated.isotypicSubmodule`, `ExpSchwartzModulated.isClosed_isotypicSubmodule`,
  `ExpSchwartzModulated.isotypicEquivExpSchwartzPos`: the closed $G_1$-isotypic Fréchet subspace
  $H^0(\chi|_{G_1}, \mathcal{S}_E(G)) \simeq_L \mathcal{S}_E(\mathbb{R}_{>0})$.
- `ExpSchwartzModulated.isotypicProjCLM`, `ExpSchwartzModulated.range_isotypicProjCLM`,
  `ExpSchwartzModulated.isotypicProjCLM_comp_diffOpCLM`: the continuous Haar isotypic projector
  $\Phi_{\chi|_{G_1}}$ onto $H^0(\chi|_{G_1}, \mathcal{S}_E(G))$ and its commutation with
  $P_\gamma$.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function MeasureTheory Set Topology
open scoped ComplexOrder ContDiff NNReal Uniformity

namespace PeriodicSchauder

open ModulatedBruhat

/-! ### Evaluation of `ExpSchwartzTorusReal d PUnit` on $\mathbb{T}^d \times \mathbb{R}$ -/

/-- Canonical evaluation of `F : ExpSchwartzTorusReal d Unit` at
`(t, u) : Multiplicative (UnitAddTorus (Fin d)) × ℝ`. -/
def evalTorusReal {d : ℕ} (F : ExpSchwartzTorusReal d Unit)
    (t : Multiplicative (UnitAddTorus (Fin d))) (u : ℝ) : ℂ :=
  F.toFun (torusLift t) () u

/-- `evalTorusReal` agrees with `toFun` on any real lift `z : Fin d → ℝ`. -/
theorem evalTorusReal_mk {d : ℕ} (F : ExpSchwartzTorusReal d Unit) (z : Fin d → ℝ) (u : ℝ) :
    evalTorusReal F (Multiplicative.ofAdd fun i ↦ (z i : UnitAddCircle)) u =
      F.toFun z () u := by
  have heq : ((fun i ↦ (z i : UnitAddCircle)) : UnitAddTorus (Fin d)) =
      fun i ↦ ((torusLift (Multiplicative.ofAdd fun j ↦ (z j : UnitAddCircle)) i : ℝ) :
        UnitAddCircle) := by
    have hmk := mk_torusLift (Multiplicative.ofAdd fun j ↦ (z j : UnitAddCircle))
    exact (congrArg Multiplicative.toAdd hmk).symm
  obtain ⟨k, hk⟩ := TauCeti.UnitAddTorus.coe_eq_coe_iff.mp heq
  unfold evalTorusReal
  have hk' : torusLift (Multiplicative.ofAdd fun j ↦ (z j : UnitAddCircle)) =
      fun i ↦ z i + (k i : ℝ) := hk
  rw [hk']
  exact F.periodic' z k () u

/-- Point evaluation `F ↦ evalTorusReal F t u` is continuous on `ExpSchwartzTorusReal d Unit`. -/
theorem continuous_evalTorusReal {d : ℕ} (t : Multiplicative (UnitAddTorus (Fin d))) (u : ℝ) :
    Continuous (fun F : ExpSchwartzTorusReal d Unit ↦ evalTorusReal F t u) :=
  ExpSchwartzTorusReal.continuous_eval (torusLift t) () u

/-! ### The exponentially decaying Schwartz–Bruhat space $\mathcal{S}_E(G)$ -/

/-- The exponentially decaying Schwartz–Bruhat space $\mathcal{S}_E(G)$ on an
$\mathbb{R}_{>0}$-modulated group `(G, M)`. -/
structure ExpSchwartzModulated {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] (M : ModulatedGroup G) where
  /-- Underlying complex-valued function on `G`. -/
  toFun : G → ℂ
  /-- Smooth exponentially decaying factorization through a torus homomorphism on $G_1$. -/
  exists_factor' : ∃ (L : TorusHom M.kerMod) (F : ExpSchwartzTorusReal L.dim Unit),
    ∀ x : G, toFun x = evalTorusReal F (L.proj (M.logSplitEquiv x).1) (M.logMod x)

namespace ExpSchwartzModulated

section AlgebraAndTopology

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {M : ModulatedGroup G}

@[ext]
theorem ext {f g : ExpSchwartzModulated M} (h : ∀ x : G, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

/-- Embed `F : ExpSchwartzTorusReal L.dim Unit` into `ExpSchwartzModulated M` along `L`. -/
def ofTorusReal (M : ModulatedGroup G) (L : TorusHom M.kerMod)
    (F : ExpSchwartzTorusReal L.dim Unit) : ExpSchwartzModulated M where
  toFun x := evalTorusReal F (L.proj (M.logSplitEquiv x).1) (M.logMod x)
  exists_factor' := ⟨L, F, fun _ ↦ rfl⟩

@[simp] theorem ofTorusReal_toFun (M : ModulatedGroup G) (L : TorusHom M.kerMod)
    (F : ExpSchwartzTorusReal L.dim Unit) (x : G) :
    (ofTorusReal M L F).toFun x = evalTorusReal F (L.proj (M.logSplitEquiv x).1) (M.logMod x) :=
  rfl

omit [T2Space G] in
theorem evalTorusReal_prod_left (L₁ L₂ : TorusHom M.kerMod)
    (F : ExpSchwartzTorusReal L₁.dim Unit) (g : M.kerMod) (u : ℝ) :
    evalTorusReal
        (ExpSchwartzTorusReal.pullbackShearCLM (finIndexProjCLM (Fin.castAdd L₂.dim))
          (finIndexProjCLM_maps_int _) 0 0 id 0 F)
        ((L₁.prod L₂).proj g) u =
      evalTorusReal F (L₁.proj g) u := by
  let z : Fin (L₁.dim + L₂.dim) → ℝ := torusLift ((L₁.prod L₂).proj g)
  have hmk : (L₁.prod L₂).proj g = Multiplicative.ofAdd (fun i ↦ (z i : UnitAddCircle)) :=
    (mk_torusLift _).symm
  have hmk1 : L₁.proj g =
      Multiplicative.ofAdd (fun i ↦ (z (Fin.castAdd L₂.dim i) : UnitAddCircle)) := by
    apply Multiplicative.toAdd.injective
    ext i
    have hi := congrArg (fun t ↦ (Multiplicative.toAdd t) (Fin.castAdd L₂.dim i)) hmk
    rw [TorusHom.prod_proj_castAdd] at hi
    exact hi
  let G : ExpSchwartzTorusReal (L₁.dim + L₂.dim) Unit :=
    ExpSchwartzTorusReal.pullbackShearCLM (finIndexProjCLM (Fin.castAdd L₂.dim))
      (finIndexProjCLM_maps_int _) 0 0 id 0 F
  change evalTorusReal G ((L₁.prod L₂).proj g) u = evalTorusReal F (L₁.proj g) u
  rw [hmk, hmk1, evalTorusReal_mk, evalTorusReal_mk]
  simp only [G, ExpSchwartzTorusReal.pullbackShearCLM_toFun, add_zero, smul_zero, id_eq]
  rfl

omit [T2Space G] in
theorem evalTorusReal_prod_right (L₁ L₂ : TorusHom M.kerMod)
    (F : ExpSchwartzTorusReal L₂.dim Unit) (g : M.kerMod) (u : ℝ) :
    evalTorusReal
        (ExpSchwartzTorusReal.pullbackShearCLM (finIndexProjCLM (Fin.natAdd L₁.dim))
          (finIndexProjCLM_maps_int _) 0 0 id 0 F)
        ((L₁.prod L₂).proj g) u =
      evalTorusReal F (L₂.proj g) u := by
  let z : Fin (L₁.dim + L₂.dim) → ℝ := torusLift ((L₁.prod L₂).proj g)
  have hmk : (L₁.prod L₂).proj g = Multiplicative.ofAdd (fun i ↦ (z i : UnitAddCircle)) :=
    (mk_torusLift _).symm
  have hmk2 : L₂.proj g =
      Multiplicative.ofAdd (fun i ↦ (z (Fin.natAdd L₁.dim i) : UnitAddCircle)) := by
    apply Multiplicative.toAdd.injective
    ext i
    have hi := congrArg (fun t ↦ (Multiplicative.toAdd t) (Fin.natAdd L₁.dim i)) hmk
    rw [TorusHom.prod_proj_natAdd] at hi
    exact hi
  let G : ExpSchwartzTorusReal (L₁.dim + L₂.dim) Unit :=
    ExpSchwartzTorusReal.pullbackShearCLM (finIndexProjCLM (Fin.natAdd L₁.dim))
      (finIndexProjCLM_maps_int _) 0 0 id 0 F
  change evalTorusReal G ((L₁.prod L₂).proj g) u = evalTorusReal F (L₂.proj g) u
  rw [hmk, hmk2, evalTorusReal_mk, evalTorusReal_mk]
  simp only [G, ExpSchwartzTorusReal.pullbackShearCLM_toFun, add_zero, smul_zero, id_eq]
  rfl

instance instZero : Zero (ExpSchwartzModulated M) where
  zero :=
    { toFun := fun _ ↦ 0
      exists_factor' := ⟨TorusHom.trivial M.kerMod, 0, fun _ ↦ rfl⟩ }

instance instInhabited : Inhabited (ExpSchwartzModulated M) := ⟨0⟩

@[simp] theorem zero_toFun (x : G) : (0 : ExpSchwartzModulated M).toFun x = 0 := rfl

instance instAdd : Add (ExpSchwartzModulated M) where
  add f g :=
    { toFun := fun x ↦ f.toFun x + g.toFun x
      exists_factor' := by
        obtain ⟨L₁, F₁, h₁⟩ := f.exists_factor'
        obtain ⟨L₂, F₂, h₂⟩ := g.exists_factor'
        refine ⟨L₁.prod L₂,
          ExpSchwartzTorusReal.pullbackShearCLM (finIndexProjCLM (Fin.castAdd L₂.dim))
            (finIndexProjCLM_maps_int _) 0 0 id 0 F₁ +
          ExpSchwartzTorusReal.pullbackShearCLM (finIndexProjCLM (Fin.natAdd L₁.dim))
            (finIndexProjCLM_maps_int _) 0 0 id 0 F₂, fun x ↦ ?_⟩
        rw [h₁ x, h₂ x, ← evalTorusReal_prod_left L₁ L₂ F₁ (M.logSplitEquiv x).1 (M.logMod x),
          ← evalTorusReal_prod_right L₁ L₂ F₂ (M.logSplitEquiv x).1 (M.logMod x)]
        rfl }

@[simp] theorem add_toFun (f g : ExpSchwartzModulated M) (x : G) :
    (f + g).toFun x = f.toFun x + g.toFun x := rfl

instance instNeg : Neg (ExpSchwartzModulated M) where
  neg f :=
    { toFun := fun x ↦ -f.toFun x
      exists_factor' := by
        obtain ⟨L, F, hF⟩ := f.exists_factor'
        exact ⟨L, -F, fun x ↦ by rw [hF x]; rfl⟩ }

@[simp] theorem neg_toFun (f : ExpSchwartzModulated M) (x : G) :
    (-f).toFun x = -f.toFun x := rfl

instance instSub : Sub (ExpSchwartzModulated M) where
  sub f g :=
    { toFun := fun x ↦ f.toFun x - g.toFun x
      exists_factor' := by
        obtain ⟨L₁, F₁, h₁⟩ := f.exists_factor'
        obtain ⟨L₂, F₂, h₂⟩ := g.exists_factor'
        refine ⟨L₁.prod L₂,
          ExpSchwartzTorusReal.pullbackShearCLM (finIndexProjCLM (Fin.castAdd L₂.dim))
            (finIndexProjCLM_maps_int _) 0 0 id 0 F₁ -
          ExpSchwartzTorusReal.pullbackShearCLM (finIndexProjCLM (Fin.natAdd L₁.dim))
            (finIndexProjCLM_maps_int _) 0 0 id 0 F₂, fun x ↦ ?_⟩
        rw [h₁ x, h₂ x, ← evalTorusReal_prod_left L₁ L₂ F₁ (M.logSplitEquiv x).1 (M.logMod x),
          ← evalTorusReal_prod_right L₁ L₂ F₂ (M.logSplitEquiv x).1 (M.logMod x)]
        rfl }

@[simp] theorem sub_toFun (f g : ExpSchwartzModulated M) (x : G) :
    (f - g).toFun x = f.toFun x - g.toFun x := rfl

instance instSMul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ] :
    SMul 𝕜 (ExpSchwartzModulated M) where
  smul c f :=
    { toFun := fun x ↦ c • f.toFun x
      exists_factor' := by
        obtain ⟨L, F, hF⟩ := f.exists_factor'
        exact ⟨L, c • F, fun x ↦ by rw [hF x]; rfl⟩ }

@[simp] theorem smul_toFun {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ]
    (c : 𝕜) (f : ExpSchwartzModulated M) (x : G) :
    (c • f).toFun x = c • f.toFun x := rfl

instance instNSMul : SMul ℕ (ExpSchwartzModulated M) where
  smul n f :=
    { toFun := fun x ↦ n • f.toFun x
      exists_factor' := by
        obtain ⟨L, F, hF⟩ := f.exists_factor'
        exact ⟨L, n • F, fun x ↦ by rw [hF x]; rfl⟩ }

instance instZSMul : SMul ℤ (ExpSchwartzModulated M) where
  smul n f :=
    { toFun := fun x ↦ n • f.toFun x
      exists_factor' := by
        obtain ⟨L, F, hF⟩ := f.exists_factor'
        exact ⟨L, n • F, fun x ↦ by rw [hF x]; rfl⟩ }

theorem toFun_injective : Function.Injective (toFun : ExpSchwartzModulated M → _) :=
  fun _ _ h ↦ ext fun x ↦ congrFun h x

instance instAddCommGroup : AddCommGroup (ExpSchwartzModulated M) :=
  toFun_injective.addCommGroup toFun rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModule {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ] :
    Module 𝕜 (ExpSchwartzModulated M) :=
  toFun_injective.module 𝕜
    { toFun := toFun, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } fun _ _ ↦ rfl

instance instIsScalarTower {𝕜 𝕜' : Type*} [NormedField 𝕜] [NormedSpace 𝕜 ℂ] [SMulCommClass ℝ 𝕜 ℂ]
    [NormedField 𝕜'] [NormedSpace 𝕜' ℂ] [SMulCommClass ℝ 𝕜' ℂ] [SMul 𝕜 𝕜']
    [IsScalarTower 𝕜 𝕜' ℂ] : IsScalarTower 𝕜 𝕜' (ExpSchwartzModulated M) where
  smul_assoc a b f := ext fun x ↦ smul_assoc a b (f.toFun x)

/-- Step pullback linear map `ExpSchwartzTorusReal L.dim Unit →ₗ[ℂ] ExpSchwartzModulated M`. -/
def stepMap (M : ModulatedGroup G) (L : TorusHom M.kerMod) :
    ExpSchwartzTorusReal L.dim Unit →ₗ[ℂ] ExpSchwartzModulated M where
  toFun := ofTorusReal M L
  map_add' _ _ := ext fun _ ↦ rfl
  map_smul' _ _ := ext fun _ ↦ rfl

@[simp] theorem stepMap_apply (M : ModulatedGroup G) (L : TorusHom M.kerMod)
    (F : ExpSchwartzTorusReal L.dim Unit) (x : G) :
    (stepMap M L F).toFun x = evalTorusReal F (L.proj (M.logSplitEquiv x).1) (M.logMod x) := rfl

/-- The canonical locally convex inductive limit topology on `ExpSchwartzModulated M`. -/
@[instance_reducible]
instance instTopologicalSpace : TopologicalSpace (ExpSchwartzModulated M) :=
  TauCeti.finalLocallyConvexTopology
    (fun L : TorusHom M.kerMod ↦ (stepMap M L).restrictScalars ℝ)

instance instIsTopologicalAddGroup : IsTopologicalAddGroup (ExpSchwartzModulated M) :=
  inferInstance

instance instContinuousSMulReal : ContinuousSMul ℝ (ExpSchwartzModulated M) :=
  inferInstance

instance instLocallyConvexSpace : LocallyConvexSpace ℝ (ExpSchwartzModulated M) :=
  inferInstance

instance instContinuousSMulComplex : ContinuousSMul ℂ (ExpSchwartzModulated M) :=
  TauCeti.FinalLocallyConvexTopology.continuousSMul (𝕜 := ℂ)
    (fun L : TorusHom M.kerMod ↦ stepMap M L)

instance instPolynormableSpaceComplex : PolynormableSpace ℂ (ExpSchwartzModulated M) :=
  TauCeti.FinalLocallyConvexTopology.polynormableSpace (𝕜 := ℂ)
    (fun L : TorusHom M.kerMod ↦ stepMap M L)

/-- The continuous linear step map `ExpSchwartzTorusReal L.dim Unit →L[ℂ] ExpSchwartzModulated M`.
-/
def stepCLM (M : ModulatedGroup G) (L : TorusHom M.kerMod) :
    ExpSchwartzTorusReal L.dim Unit →L[ℂ] ExpSchwartzModulated M where
  toLinearMap := stepMap M L
  cont := TauCeti.FinalLocallyConvexTopology.continuous
    (fun L' : TorusHom M.kerMod ↦ (stepMap M L').restrictScalars ℝ) L

@[simp] theorem stepCLM_apply (M : ModulatedGroup G) (L : TorusHom M.kerMod)
    (F : ExpSchwartzTorusReal L.dim Unit) (x : G) :
    (stepCLM M L F).toFun x = evalTorusReal F (L.proj (M.logSplitEquiv x).1) (M.logMod x) := rfl

/-- Point evaluation at `x : G` is continuous on `ExpSchwartzModulated M`. -/
theorem continuous_eval (x : G) : Continuous (fun f : ExpSchwartzModulated M ↦ f.toFun x) := by
  let ev : ExpSchwartzModulated M →ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ f.toFun x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
    (fun L : TorusHom M.kerMod ↦ (stepMap M L).restrictScalars ℝ) ev).mpr fun L ↦
    continuous_evalTorusReal (L.proj (M.logSplitEquiv x).1) (M.logMod x)

instance instT2Space : T2Space (ExpSchwartzModulated M) := by
  refine ⟨fun f g hfg ↦ ?_⟩
  have hne : ∃ x : G, f.toFun x ≠ g.toFun x := by
    by_contra! hall; exact hfg (ext hall)
  obtain ⟨x, hx⟩ := hne
  obtain ⟨U, V, hU, hV, hfU, hgV, hdisj⟩ := t2_separation hx
  exact ⟨_, _, hU.preimage (continuous_eval x), hV.preimage (continuous_eval x),
    hfU, hgV, hdisj.preimage _⟩

end AlgebraAndTopology

/-! ### Countable LF-space presentation and webbedness when $G$ is second-countable -/

section SecondCountable

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [SecondCountableTopology G] (M : ModulatedGroup G)

/-- `SecondCountableTopology` instance on $G_1 = \ker(|\cdot|_G)$ inherited from `G`. -/
instance secondCountableTopology_kerMod : SecondCountableTopology M.kerMod :=
  Topology.IsInducing.subtypeVal.secondCountableTopology

/-- Every step `stepMap M L` factors through `SchwartzBruhatCompact.enumTorusHom M.kerMod N`. -/
theorem exists_factor_enumTorusHom (L : TorusHom M.kerMod) :
    ∃ (N : ℕ) (idx : Fin L.dim → Fin N),
      stepMap M L = (stepMap M (SchwartzBruhatCompact.enumTorusHom M.kerMod N)).comp
        (ExpSchwartzTorusReal.pullbackShearCLM (finIndexProjCLM idx)
          (finIndexProjCLM_maps_int idx) 0 0 id 0).toLinearMap := by
  choose m hm using fun i : Fin L.dim ↦
    SchwartzBruhatCompact.surjective_dualEnum M.kerMod (L.coordChar i)
  let N : ℕ := (Finset.univ.sup m) + 1
  let idx : Fin L.dim → Fin N := fun i ↦
    ⟨m i, Nat.lt_succ_of_le (Finset.le_sup (f := m) (Finset.mem_univ i))⟩
  refine ⟨N, idx, LinearMap.ext fun F ↦ ext fun x ↦ ?_⟩
  let Gf : ExpSchwartzTorusReal N Unit :=
    ExpSchwartzTorusReal.pullbackShearCLM (finIndexProjCLM idx)
      (finIndexProjCLM_maps_int idx) 0 0 id 0 F
  change evalTorusReal F (L.proj (M.logSplitEquiv x).1) (M.logMod x) =
    evalTorusReal Gf ((SchwartzBruhatCompact.enumTorusHom M.kerMod N).proj (M.logSplitEquiv x).1)
      (M.logMod x)
  let k := (M.logSplitEquiv x).1
  let z : Fin N → ℝ := torusLift ((SchwartzBruhatCompact.enumTorusHom M.kerMod N).proj k)
  have hmkN : (SchwartzBruhatCompact.enumTorusHom M.kerMod N).proj k =
      Multiplicative.ofAdd (fun j ↦ (z j : UnitAddCircle)) := (mk_torusLift _).symm
  have hmkL : L.proj k = Multiplicative.ofAdd (fun i ↦ (z (idx i) : UnitAddCircle)) := by
    apply Multiplicative.toAdd.injective
    ext i
    have hcoord := congrArg (fun t ↦ (Multiplicative.toAdd t) (idx i)) hmkN
    have hchar : SchwartzBruhatCompact.dualEnum M.kerMod (m i) k = L.coordChar i k :=
      congrArg (fun χ ↦ χ k) (hm i)
    have hval : (Multiplicative.toAdd ((SchwartzBruhatCompact.enumTorusHom M.kerMod N).proj k))
        (idx i) = (Multiplicative.toAdd (L.proj k)) i := by
      change Multiplicative.toAdd (circleMulEquivUnitAddCircle
        (SchwartzBruhatCompact.dualEnum M.kerMod (m i) k)) = _
      rw [hchar]
      change Multiplicative.toAdd (circleMulEquivUnitAddCircle
        (AddCircle.toCircle ((Multiplicative.toAdd (L.proj k)) i))) = _
      rw [circleMulEquivUnitAddCircle_toCircle, toAdd_ofAdd]
    rw [hval] at hcoord
    exact hcoord
  rw [hmkN, hmkL, evalTorusReal_mk, evalTorusReal_mk]
  simp only [Gf, ExpSchwartzTorusReal.pullbackShearCLM_toFun, add_zero, smul_zero, id_eq]
  rfl

/-- For second-countable modulated `G`, the topology of `ExpSchwartzModulated M` coincides with
the countable locally convex inductive limit of Fréchet spaces `ExpSchwartzTorusReal N Unit`. -/
theorem eq_countable_finalTopology :
    (instTopologicalSpace (M := M)) =
      TauCeti.finalLocallyConvexTopology
        (fun N : ℕ ↦
          (stepMap M (SchwartzBruhatCompact.enumTorusHom M.kerMod N)).restrictScalars ℝ) := by
  classical
  refine TauCeti.FinalLocallyConvexTopology.eq_of_sum_factor _ _ ?_ ?_
  · intro L
    obtain ⟨N, idx, hfac⟩ := exists_factor_enumTorusHom M L
    let a : ∀ n : ℕ, ExpSchwartzTorusReal L.dim Unit →ₗ[ℝ] ExpSchwartzTorusReal n Unit :=
      fun n ↦
        if h : n = N then
          h ▸ (ExpSchwartzTorusReal.pullbackShearCLM (finIndexProjCLM idx)
            (finIndexProjCLM_maps_int idx) 0 0 id 0).toLinearMap.restrictScalars ℝ
        else 0
    refine ⟨{N}, a, fun j hj ↦ ?_, ?_⟩
    · rw [Finset.mem_singleton] at hj; subst hj
      simp only [a, ↓reduceDIte]
      exact (ExpSchwartzTorusReal.pullbackShearCLM (finIndexProjCLM idx)
        (finIndexProjCLM_maps_int idx) 0 0 id 0).continuous
    · rw [Finset.sum_singleton]
      simp only [a, ↓reduceDIte]
      ext F x
      exact congrArg (fun φ ↦ (φ F).toFun x) hfac.symm
  · intro N
    let L₀ : TorusHom M.kerMod := SchwartzBruhatCompact.enumTorusHom M.kerMod N
    let a : ∀ L : TorusHom M.kerMod,
        ExpSchwartzTorusReal N Unit →ₗ[ℝ] ExpSchwartzTorusReal L.dim Unit := fun L ↦
      if h : L = L₀ then h ▸ (LinearMap.id : ExpSchwartzTorusReal N Unit →ₗ[ℝ]
        ExpSchwartzTorusReal L₀.dim Unit) else 0
    refine ⟨{L₀}, a, fun L hL ↦ ?_, ?_⟩
    · rw [Finset.mem_singleton] at hL; subst hL
      simp only [a, ↓reduceDIte]
      exact continuous_id
    · rw [Finset.sum_singleton]
      simp only [a, ↓reduceDIte]
      rfl

/-- `ExpSchwartzModulated M` is a De Wilde webbed space whenever `G` is second-countable. -/
theorem webbedSpace_of_secondCountable : WebbedSpace ℂ (ExpSchwartzModulated M) := by
  refine WebbedSpace.of_iUnion_range_eq_univ
    (fun N : ℕ ↦ stepCLM M (SchwartzBruhatCompact.enumTorusHom M.kerMod N)) ?_
  ext f
  refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
  obtain ⟨L, F, hF⟩ := f.exists_factor'
  obtain ⟨N, idx, hfac⟩ := exists_factor_enumTorusHom M L
  refine Set.mem_iUnion.mpr ⟨N, ExpSchwartzTorusReal.pullbackShearCLM (finIndexProjCLM idx)
    (finIndexProjCLM_maps_int idx) 0 0 id 0 F, ?_⟩
  have h1 := congrArg (fun φ ↦ φ F) hfac
  ext x
  exact (congrArg (fun g : ExpSchwartzModulated M ↦ g.toFun x) h1.symm).trans (hF x).symm

end SecondCountable

/-! ### Canonical independence from the choice of homomorphic section -/

section SectionIndependence

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

omit [T2Space G] in
/-- Any two sections of the same modulus homomorphism differ on a torus quotient `L` by a linear
drift `u ↦ u • v`. -/
theorem exists_shear_velocity {M₁ M₂ : ModulatedGroup G} (hmod : M₁.mod = M₂.mod)
    (L : TorusHom M₁.kerMod) :
    ∃ v : Fin L.dim → ℝ, ∀ (x : G),
      L.proj (M₁.logSplitEquiv x).1 =
        L.proj ⟨(M₂.logSplitEquiv x).1.1, M₁.mem_kerMod_iff.mpr <| by
          rw [hmod]; exact M₂.mem_kerMod_iff.mp (M₂.logSplitEquiv x).1.2⟩ *
        Multiplicative.ofAdd (fun i ↦ ((M₁.logMod x * v i : ℝ) : UnitAddCircle)) := by
  let α : ℝ → M₁.kerMod := fun u ↦
    ⟨M₂.expSec u * (M₁.expSec u)⁻¹, M₁.mem_kerMod_iff.mpr <| by
      rw [map_mul, map_inv, hmod, M₂.mod_expSec, ← hmod, M₁.mod_expSec, mul_inv_cancel]⟩
  have hα_cont : Continuous α :=
    (M₂.continuous_expSec.mul M₁.continuous_expSec.inv).subtype_mk _
  have hα_add : ∀ u w : ℝ, α (u + w) = α u * α w := fun u w ↦ by
    apply Subtype.ext
    change M₂.expSec (u + w) * (M₁.expSec (u + w))⁻¹ =
      (M₂.expSec u * (M₁.expSec u)⁻¹) * (M₂.expSec w * (M₁.expSec w)⁻¹)
    rw [M₂.expSec_add, M₁.expSec_add, mul_inv]
    ac_rfl
  have hcoord : ∀ i : Fin L.dim, ∃ v : ℝ, ∀ u : ℝ,
      (Multiplicative.toAdd (L.proj (α u))) i = ((v * u : ℝ) : UnitAddCircle) := fun i ↦ by
    let φ : ℝ →+ UnitAddCircle :=
      { toFun := fun u ↦ (Multiplicative.toAdd (L.proj (α u))) i
        map_zero' := by
          have h0 : α 0 = 1 := Subtype.ext (by simp [α])
          simp [h0]
        map_add' := fun u w ↦ by simp [hα_add u w, map_mul] }
    have hφ_cont : Continuous φ := ((continuous_apply i).comp L.proj.continuous).comp hα_cont
    exact (exists_unique_hom_real_unitAddCircle φ hφ_cont).exists
  choose v hv using hcoord
  refine ⟨v, fun x ↦ ?_⟩
  have hker_eq : (M₁.logSplitEquiv x).1 =
      ⟨(M₂.logSplitEquiv x).1.1, M₁.mem_kerMod_iff.mpr <| by
        rw [hmod]; exact M₂.mem_kerMod_iff.mp (M₂.logSplitEquiv x).1.2⟩ * α (M₁.logMod x) := by
    apply Subtype.ext
    change ((M₁.splitEquiv x).1 : G) = ((M₂.splitEquiv x).1 : G) * (M₂.expSec (M₁.logMod x) *
      (M₁.expSec (M₁.logMod x))⁻¹)
    rw [M₁.coe_splitEquiv_fst, M₂.coe_splitEquiv_fst]
    have h1 : M₁.expSec (M₁.logMod x) = M₁.sec (M₁.mod x) := by
      have ha := M₁.logSplitEquiv.symm_apply_apply x
      have hb := M₁.splitEquiv.symm_apply_apply x
      rw [M₁.logSplitEquiv_symm_apply, M₁.logSplitEquiv_fst, M₁.logSplitEquiv_snd] at ha
      rw [M₁.splitEquiv_symm_apply, M₁.splitEquiv_snd] at hb
      exact mul_left_cancel (ha.trans hb.symm)
    have h2 : M₂.expSec (M₁.logMod x) = M₂.sec (M₂.mod x) := by
      have hlog_eq : M₁.logMod x = M₂.logMod x := by
        change logNNRealUnitsHomeomorph (M₁.mod x) = logNNRealUnitsHomeomorph (M₂.mod x)
        rw [hmod]
      rw [hlog_eq]
      have ha := M₂.logSplitEquiv.symm_apply_apply x
      have hb := M₂.splitEquiv.symm_apply_apply x
      rw [M₂.logSplitEquiv_symm_apply, M₂.logSplitEquiv_fst, M₂.logSplitEquiv_snd] at ha
      rw [M₂.splitEquiv_symm_apply, M₂.splitEquiv_snd] at hb
      exact mul_left_cancel (ha.trans hb.symm)
    rw [h1, h2]
    group
  rw [hker_eq, map_mul]
  congr 1
  apply Multiplicative.toAdd.injective
  ext i
  rw [hv i (M₁.logMod x), mul_comm]
  rfl

/-- Linear map underlying `equivOfModEqFwd`, preserving underlying functions on `G`. -/
def equivOfModEqFwdLM {M₁ M₂ : ModulatedGroup G} (hmod : M₁.mod = M₂.mod) :
    ExpSchwartzModulated M₁ →ₗ[ℂ] ExpSchwartzModulated M₂ where
  toFun f :=
    { toFun := f.toFun
      exists_factor' := by
        let ke : M₂.kerMod →ₜ* M₁.kerMod :=
          { toFun := fun g ↦
              ⟨g.1, M₁.mem_kerMod_iff.mpr (hmod ▸ M₂.mem_kerMod_iff.mp g.2)⟩
            map_one' := rfl
            map_mul' := fun _ _ ↦ rfl
            continuous_toFun := continuous_subtype_val.subtype_mk _ }
        obtain ⟨L, F, hF⟩ := f.exists_factor'
        obtain ⟨v, hv⟩ := exists_shear_velocity hmod L
        let F' : ExpSchwartzTorusReal L.dim Unit :=
          ExpSchwartzTorusReal.pullbackShearCLM (ContinuousLinearMap.id ℝ (Fin L.dim → ℝ))
            (fun k ↦ ⟨k, rfl⟩) v 0 id 0 F
        refine ⟨L.comp ke, F', fun x ↦ ?_⟩
        rw [hF x]
        have hlog' : M₁.logMod x = M₂.logMod x := by
          change logNNRealUnitsHomeomorph (M₁.mod x) = logNNRealUnitsHomeomorph (M₂.mod x)
          rw [hmod]
        let z : Fin L.dim → ℝ := torusLift ((L.comp ke).proj (M₂.logSplitEquiv x).1)
        have hmk2 : (L.comp ke).proj (M₂.logSplitEquiv x).1 =
            Multiplicative.ofAdd (fun i ↦ (z i : UnitAddCircle)) := (mk_torusLift _).symm
        have hmk1 : L.proj (M₁.logSplitEquiv x).1 =
            Multiplicative.ofAdd (fun i ↦ ((z + M₂.logMod x • v) i : UnitAddCircle)) := by
          rw [hv x, ← hlog']
          have hke : L.proj ⟨(M₂.logSplitEquiv x).1.1,
              M₁.mem_kerMod_iff.mpr (hmod ▸ M₂.mem_kerMod_iff.mp (M₂.logSplitEquiv x).1.2)⟩ =
              (L.comp ke).proj (M₂.logSplitEquiv x).1 := rfl
          rw [hke, hmk2]
          apply Multiplicative.toAdd.injective
          ext i
          change (z i : UnitAddCircle) + ((M₁.logMod x * v i : ℝ) : UnitAddCircle) = _
          rw [toAdd_ofAdd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hlog',
            ← QuotientAddGroup.mk_add]
        rw [hmk1, hmk2]
        change evalTorusReal (d := L.dim) F _ (M₁.logMod x) =
          evalTorusReal (d := L.dim) F' _ (M₂.logMod x)
        rw [evalTorusReal_mk, evalTorusReal_mk, hlog']
        simp [F'] }
  map_add' _ _ := ext fun _ ↦ rfl
  map_smul' _ _ := ext fun _ ↦ rfl

/-- Forward continuous linear map in `equivOfModEq`, preserving underlying functions on `G`. -/
def equivOfModEqFwd {M₁ M₂ : ModulatedGroup G} (hmod : M₁.mod = M₂.mod) :
    ExpSchwartzModulated M₁ →L[ℂ] ExpSchwartzModulated M₂ where
  toLinearMap := equivOfModEqFwdLM hmod
  cont := (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
    (fun L : TorusHom M₁.kerMod ↦ (stepMap M₁ L).restrictScalars ℝ)
    (equivOfModEqFwdLM hmod)).mpr fun L ↦ by
    let ke : M₂.kerMod →ₜ* M₁.kerMod :=
      { toFun := fun g ↦
          ⟨g.1, M₁.mem_kerMod_iff.mpr (hmod ▸ M₂.mem_kerMod_iff.mp g.2)⟩
        map_one' := rfl
        map_mul' := fun _ _ ↦ rfl
        continuous_toFun := continuous_subtype_val.subtype_mk _ }
    obtain ⟨v, hv⟩ := exists_shear_velocity hmod L
    let stepShear : ExpSchwartzTorusReal L.dim Unit →L[ℂ] ExpSchwartzTorusReal L.dim Unit :=
      ExpSchwartzTorusReal.pullbackShearCLM (ContinuousLinearMap.id ℝ (Fin L.dim → ℝ))
        (fun k ↦ ⟨k, rfl⟩) v 0 id 0
    have hEq : (equivOfModEqFwdLM hmod ∘ fun F : ExpSchwartzTorusReal L.dim Unit ↦
        stepMap M₁ L F) = (stepCLM M₂ (L.comp ke)).comp stepShear := by
      funext F; apply ext; intro x
      change evalTorusReal (d := L.dim) F (L.proj (M₁.logSplitEquiv x).1) (M₁.logMod x) =
        evalTorusReal (d := L.dim) (stepShear F) ((L.comp ke).proj (M₂.logSplitEquiv x).1)
          (M₂.logMod x)
      have hlog' : M₁.logMod x = M₂.logMod x := by
        change logNNRealUnitsHomeomorph (M₁.mod x) = logNNRealUnitsHomeomorph (M₂.mod x)
        rw [hmod]
      let z : Fin L.dim → ℝ := torusLift ((L.comp ke).proj (M₂.logSplitEquiv x).1)
      have hmk2 : (L.comp ke).proj (M₂.logSplitEquiv x).1 =
          Multiplicative.ofAdd (fun i ↦ (z i : UnitAddCircle)) := (mk_torusLift _).symm
      have hmk1 : L.proj (M₁.logSplitEquiv x).1 =
          Multiplicative.ofAdd (fun i ↦ ((z + M₂.logMod x • v) i : UnitAddCircle)) := by
        rw [hv x, ← hlog']
        have hke : L.proj ⟨(M₂.logSplitEquiv x).1.1,
            M₁.mem_kerMod_iff.mpr (hmod ▸ M₂.mem_kerMod_iff.mp (M₂.logSplitEquiv x).1.2)⟩ =
            (L.comp ke).proj (M₂.logSplitEquiv x).1 := rfl
        rw [hke, hmk2]
        apply Multiplicative.toAdd.injective
        ext i
        change (z i : UnitAddCircle) + ((M₁.logMod x * v i : ℝ) : UnitAddCircle) = _
        rw [toAdd_ofAdd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hlog',
          ← QuotientAddGroup.mk_add]
      rw [hmk1, hmk2, evalTorusReal_mk, evalTorusReal_mk, hlog']
      simp [stepShear]
    change Continuous (equivOfModEqFwdLM hmod ∘
      fun F : ExpSchwartzTorusReal L.dim Unit ↦ stepMap M₁ L F)
    rw [hEq]
    exact ((stepCLM M₂ (L.comp ke)).comp stepShear).continuous

@[simp] theorem equivOfModEqFwd_toFun {M₁ M₂ : ModulatedGroup G} (hmod : M₁.mod = M₂.mod)
    (f : ExpSchwartzModulated M₁) (x : G) :
    (equivOfModEqFwd hmod f).toFun x = f.toFun x := rfl

/-- Canonical independence of $\mathcal{S}_E(G)$ from the choice of section $\tau$: two
`ModulatedGroup G` structures with the same modulus `M₁.mod = M₂.mod` yield canonically
topologically isomorphic spaces `ExpSchwartzModulated M₁ ≃L[ℂ] ExpSchwartzModulated M₂`
preserving the underlying function on `G`. -/
def equivOfModEq {M₁ M₂ : ModulatedGroup G} (hmod : M₁.mod = M₂.mod) :
    ExpSchwartzModulated M₁ ≃L[ℂ] ExpSchwartzModulated M₂ :=
  ContinuousLinearEquiv.equivOfInverse (equivOfModEqFwd hmod) (equivOfModEqFwd hmod.symm)
    (fun _ ↦ ext fun _ ↦ rfl) (fun _ ↦ ext fun _ ↦ rfl)

@[simp] theorem equivOfModEq_toFun {M₁ M₂ : ModulatedGroup G} (hmod : M₁.mod = M₂.mod)
    (f : ExpSchwartzModulated M₁) (x : G) :
    (equivOfModEq hmod f).toFun x = f.toFun x := rfl

end SectionIndependence

/-! ### Left translation and the difference operator $P_\gamma$ -/

section TranslationsAndDiffOp

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  (M : ModulatedGroup G)

/-- Continuous left translation operator `(leftTranslateCLM M a f)(x) = f(a * x)` on
`ExpSchwartzModulated M`. -/
def leftTranslateCLM (a : G) : ExpSchwartzModulated M →L[ℂ] ExpSchwartzModulated M := by
  let a₁ : M.kerMod := (M.logSplitEquiv a).1
  let c : ℝ := M.logMod a
  have hstep : ∀ (L : TorusHom M.kerMod) (F : ExpSchwartzTorusReal L.dim Unit) (x : G),
      evalTorusReal F (L.proj (M.logSplitEquiv (a * x)).1) (M.logMod (a * x)) =
        evalTorusReal (ExpSchwartzTorusReal.shiftCLM (torusLift (L.proj a₁)) id c F)
          (L.proj (M.logSplitEquiv x).1) (M.logMod x) := by
    intro L F x
    let aL : Fin L.dim → ℝ := torusLift (L.proj a₁)
    let z : Fin L.dim → ℝ := torusLift (L.proj (M.logSplitEquiv x).1)
    have hmk_x : L.proj (M.logSplitEquiv x).1 =
        Multiplicative.ofAdd (fun i ↦ (z i : UnitAddCircle)) := (mk_torusLift _).symm
    have hmk_a : L.proj a₁ = Multiplicative.ofAdd (fun i ↦ (aL i : UnitAddCircle)) :=
      (mk_torusLift _).symm
    have hmk_ax : L.proj (M.logSplitEquiv (a * x)).1 =
        Multiplicative.ofAdd (fun i ↦ ((z + aL) i : UnitAddCircle)) := by
      have h1 : (M.logSplitEquiv (a * x)).1 = a₁ * (M.logSplitEquiv x).1 := by
        simp [a₁, M.logSplitEquiv_mul]
      rw [h1, map_mul, hmk_a, hmk_x]
      apply Multiplicative.toAdd.injective
      ext i
      change (aL i : UnitAddCircle) + (z i : UnitAddCircle) = _
      rw [toAdd_ofAdd, Pi.add_apply, add_comm, QuotientAddGroup.mk_add]
    have hlog_ax : M.logMod (a * x) = M.logMod x + c := by
      rw [M.logMod_mul, add_comm]
    rw [hmk_ax, hmk_x, hlog_ax, evalTorusReal_mk, evalTorusReal_mk]
    simp [aL]
  let lm : ExpSchwartzModulated M →ₗ[ℂ] ExpSchwartzModulated M :=
    { toFun := fun f ↦
        { toFun := fun x ↦ f.toFun (a * x)
          exists_factor' := by
            obtain ⟨L, F, hF⟩ := f.exists_factor'
            exact ⟨L, ExpSchwartzTorusReal.shiftCLM (torusLift (L.proj a₁)) id c F,
              fun x ↦ (hF (a * x)).trans (hstep L F x)⟩ }
      map_add' := fun _ _ ↦ ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ext fun _ ↦ rfl }
  refine ContinuousLinearMap.mk lm ?_
  exact (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
    (fun L : TorusHom M.kerMod ↦ (stepMap M L).restrictScalars ℝ) lm).mpr fun L ↦ by
    let sh := ExpSchwartzTorusReal.shiftCLM (Q := Unit) (torusLift (L.proj a₁)) id c
    have hEq : (lm ∘ fun F : ExpSchwartzTorusReal L.dim Unit ↦ stepMap M L F) =
        (stepCLM M L).comp sh := funext fun F ↦ ext fun x ↦ hstep L F x
    change Continuous (lm ∘ fun F : ExpSchwartzTorusReal L.dim Unit ↦ stepMap M L F)
    rw [hEq]
    exact ((stepCLM M L).comp sh).continuous

@[simp] theorem leftTranslateCLM_toFun (a : G) (f : ExpSchwartzModulated M) (x : G) :
    (leftTranslateCLM M a f).toFun x = f.toFun (a * x) := rfl

/-- The difference operator $P_\gamma : \mathcal{S}_E(G) \to \mathcal{S}_E(G)$ defined by
$P_\gamma(\phi)(x) := \phi(x) - \phi(\gamma x)$ (Equation (4.5.1.3)). -/
def diffOpCLM (γ : G) : ExpSchwartzModulated M →L[ℂ] ExpSchwartzModulated M :=
  ContinuousLinearMap.id ℂ (ExpSchwartzModulated M) - leftTranslateCLM M γ

@[simp] theorem diffOpCLM_toFun (γ : G) (f : ExpSchwartzModulated M) (x : G) :
    (diffOpCLM M γ f).toFun x = f.toFun x - f.toFun (γ * x) := rfl

end TranslationsAndDiffOp

/-! ### $G_1$-isotypic subspace $H^0(\chi|_{G_1}, \mathcal{S}_E(G))$ and Haar projector -/

section IsotypicTheory

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  (M : ModulatedGroup G)

/-- Restriction of a continuous character `χ : G →ₜ* Circle` to the compact kernel $G_1$. -/
def restrictCharKerMod (χ : G →ₜ* Circle) : M.kerMod →ₜ* Circle where
  toFun g := χ g.1
  map_one' := χ.map_one
  map_mul' g₁ g₂ := χ.map_mul g₁.1 g₂.1
  continuous_toFun := χ.continuous.comp continuous_subtype_val

/-- The $G_1$-isotypic subspace $H^0(\chi|_{G_1}, \mathcal{S}_E(G)) \subset \mathcal{S}_E(G)$
of functions satisfying $f(g x) = \chi(g) f(x)$ for all $g \in G_1$ and $x \in G$. -/
def isotypicSubmodule (χ : G →ₜ* Circle) : Submodule ℂ (ExpSchwartzModulated M) where
  carrier := {f | ∀ (g : M.kerMod) (x : G), f.toFun ((g : G) * x) = (χ (g : G) : ℂ) * f.toFun x}
  add_mem' {f₁ f₂} h₁ h₂ g x := by simp [h₁ g x, h₂ g x, mul_add]
  zero_mem' _ _ := by simp
  smul_mem' c {f} hf g x := by simp [hf g x]; ring

/-- $H^0(\chi|_{G_1}, \mathcal{S}_E(G))$ is a closed subspace of $\mathcal{S}_E(G)$. -/
theorem isClosed_isotypicSubmodule (χ : G →ₜ* Circle) :
    IsClosed (isotypicSubmodule M χ : Set (ExpSchwartzModulated M)) := by
  have hEq : (isotypicSubmodule M χ : Set (ExpSchwartzModulated M)) =
      ⋂ (g : M.kerMod) (x : G),
        {f : ExpSchwartzModulated M | f.toFun ((g : G) * x) = (χ (g : G) : ℂ) * f.toFun x} := by
    ext f; simp [isotypicSubmodule]
  rw [hEq]
  exact isClosed_iInter fun g ↦ isClosed_iInter fun x ↦
    isClosed_eq (continuous_eval ((g : G) * x)) (continuous_const.mul (continuous_eval x))

/-- Lift `ψ : ExpSchwartzReal` to `(z, (), u) ↦ exp (2π i z_0) * ψ(u)` in
`ExpSchwartzTorusReal 1 Unit`. -/
def liftChar1DFun (ψ : ExpSchwartzReal) : ExpSchwartzTorusReal 1 Unit where
  toFun z _ u := Complex.exp ((2 * Real.pi * z 0 : ℝ) * Complex.I) * ψ.eval u
  periodic' z k _ u := by
    have hadd : ((2 * Real.pi * (z 0 + (k 0 : ℝ)) : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * z 0 : ℝ) : ℂ) * Complex.I + (k 0 : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [hadd, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  smooth' _ := by
    have he : ContDiff ℝ ∞ fun z : Fin 1 → ℝ ↦
        Complex.exp ((2 * Real.pi * z 0 : ℝ) * Complex.I) :=
      Complex.contDiff_exp.comp
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff)).mul
          contDiff_const)
    exact (he.comp contDiff_fst).mul (ψ.contDiff_eval.comp contDiff_snd)
  decay' α m := by
    let fstCLM : ((Fin 1 → ℝ) × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
        (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ℝ)
    let sndCLM : ((Fin 1 → ℝ) × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ℝ
    let efun : ℝ → ℂ := fun t ↦ Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)
    have he_sm : ContDiff ℝ ∞ efun := Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)
    let Mval : ℝ := ∑ j ∈ Finset.range (m + 1), ExpSchwartzTorusReal.seminorm ℂ 0 Unit α j ψ
    let C : ℝ := (∑ i ∈ Finset.range (m + 1),
      (m.choose i : ℝ) * ((2 * Real.pi) ^ i * ‖fstCLM‖ ^ i) * ‖sndCLM‖ ^ (m - i)) * Mval
    refine ⟨C, fun _ p ↦ ?_⟩
    have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := m)
      (he_sm.comp fstCLM.contDiff) (ψ.contDiff_eval.comp sndCLM.contDiff) p
      (WithTop.coe_le_coe.2 le_top)
    calc Real.exp ((α : ℝ) * |p.2|) *
          ‖iteratedFDeriv ℝ m (fun x : (Fin 1 → ℝ) × ℝ ↦ efun (fstCLM x) * ψ.eval (sndCLM x)) p‖
        ≤ Real.exp ((α : ℝ) * |p.2|) * ∑ i ∈ Finset.range (m + 1),
            (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (efun ∘ fstCLM) p‖ *
              ‖iteratedFDeriv ℝ (m - i) (ψ.eval ∘ sndCLM) p‖ :=
          mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
      _ = ∑ i ∈ Finset.range (m + 1),
            (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (efun ∘ fstCLM) p‖ *
              (Real.exp ((α : ℝ) * |p.2|) * ‖iteratedFDeriv ℝ (m - i) (ψ.eval ∘ sndCLM) p‖) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ i ∈ Finset.range (m + 1),
            (m.choose i : ℝ) * ((2 * Real.pi) ^ i * ‖fstCLM‖ ^ i) *
              (‖sndCLM‖ ^ (m - i) * Mval) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have h1 := fstCLM.norm_iteratedFDeriv_comp_right_le he_sm p (i := i)
            (WithTop.coe_le_coe.2 le_top)
          have h1' : ‖iteratedFDeriv ℝ i (efun ∘ fstCLM) p‖ ≤ (2 * Real.pi) ^ i * ‖fstCLM‖ ^ i := by
            have hbd := ExpSchwartzReal.norm_iteratedFDeriv_exp_I_mul_le (2 * Real.pi) i (fstCLM p)
            rw [abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hbd
            exact h1.trans (mul_le_mul_of_nonneg_right hbd (by positivity))
          have h2 := sndCLM.norm_iteratedFDeriv_comp_right_le ψ.contDiff_eval p (i := m - i)
            (WithTop.coe_le_coe.2 le_top)
          have hψ_bd :
              Real.exp ((α : ℝ) * |p.2|) * ‖iteratedFDeriv ℝ (m - i) ψ.eval p.2‖ ≤ Mval := by
            rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
            exact (norm_iteratedDeriv_slice_le ψ α (m - i) Fin.elim0 p.2).trans
              (Finset.single_le_sum (f := fun r ↦ ExpSchwartzTorusReal.seminorm ℂ 0 Unit α r ψ)
                (fun _ _ ↦ apply_nonneg _ _)
                (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le m i))))
          have h2' : Real.exp ((α : ℝ) * |p.2|) * ‖iteratedFDeriv ℝ (m - i) (ψ.eval ∘ sndCLM) p‖ ≤
              ‖sndCLM‖ ^ (m - i) * Mval := by
            calc Real.exp ((α : ℝ) * |p.2|) * ‖iteratedFDeriv ℝ (m - i) (ψ.eval ∘ sndCLM) p‖
                ≤ Real.exp ((α : ℝ) * |p.2|) *
                    (‖iteratedFDeriv ℝ (m - i) ψ.eval p.2‖ * ‖sndCLM‖ ^ (m - i)) :=
                  mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
              _ = ‖sndCLM‖ ^ (m - i) *
                    (Real.exp ((α : ℝ) * |p.2|) * ‖iteratedFDeriv ℝ (m - i) ψ.eval p.2‖) := by ring
              _ ≤ ‖sndCLM‖ ^ (m - i) * Mval := mul_le_mul_of_nonneg_left hψ_bd (by positivity)
          exact mul_le_mul (mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg _)) h2'
            (by positivity) (by positivity)
      _ = C := by
          dsimp only [C]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Continuous linear map `ExpSchwartzReal →L[ℂ] ExpSchwartzTorusReal 1 Unit` multiplying by
the circle character `exp (2π i z_0)`. -/
def liftChar1DCLM : ExpSchwartzReal →L[ℂ] ExpSchwartzTorusReal 1 Unit := by
  let lm : ExpSchwartzReal →ₗ[ℂ] ExpSchwartzTorusReal 1 Unit :=
    { toFun := liftChar1DFun
      map_add' := fun _ _ ↦ ExpSchwartzTorusReal.ext fun _ _ _ ↦ mul_add _ _ _
      map_smul' := fun _ _ ↦ ExpSchwartzTorusReal.ext fun _ _ _ ↦ by
        simp [liftChar1DFun]; ring }
  refine ContinuousLinearMap.mk lm ?_
  refine WithSeminorms.continuous_of_isBounded (ExpSchwartzTorusReal.withSeminorms ℂ)
    (ExpSchwartzTorusReal.withSeminorms ℂ) lm fun ⟨α, m⟩ ↦ ?_
  let fstCLM : ((Fin 1 → ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ℝ)
  let sndCLM : ((Fin 1 → ℝ) × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ℝ
  let s : Finset (ℕ × ℕ) := (Finset.range (m + 1)).image fun j ↦ (α, j)
  let C : ℝ≥0 := ⟨∑ i ∈ Finset.range (m + 1),
    (m.choose i : ℝ) * ((2 * Real.pi) ^ i * ‖fstCLM‖ ^ i) * ‖sndCLM‖ ^ (m - i),
    Finset.sum_nonneg fun _ _ ↦ by positivity⟩
  refine ⟨s, C, ?_⟩
  refine Seminorm.le_def.2 fun (ψ : ExpSchwartzReal) ↦ ?_
  let Mval : ℝ := (s.sup (ExpSchwartzTorusReal.seminormFamily ℂ 0 Unit)) ψ
  have hM0 : 0 ≤ Mval := apply_nonneg _ ψ
  refine ExpSchwartzTorusReal.seminorm_le_bound ℂ α m (liftChar1DFun ψ)
    (mul_nonneg C.2 hM0) fun _ p ↦ ?_
  let efun : ℝ → ℂ := fun t ↦ Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)
  have he_sm : ContDiff ℝ ∞ efun := Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)
  have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := m)
    (he_sm.comp fstCLM.contDiff) (ψ.contDiff_eval.comp sndCLM.contDiff) p
    (WithTop.coe_le_coe.2 le_top)
  calc Real.exp ((α : ℝ) * |p.2|) *
        ‖iteratedFDeriv ℝ m (fun x : (Fin 1 → ℝ) × ℝ ↦ efun (fstCLM x) * ψ.eval (sndCLM x)) p‖
      ≤ Real.exp ((α : ℝ) * |p.2|) * ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (efun ∘ fstCLM) p‖ *
            ‖iteratedFDeriv ℝ (m - i) (ψ.eval ∘ sndCLM) p‖ :=
        mul_le_mul_of_nonneg_left hmul (Real.exp_pos _).le
    _ = ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (efun ∘ fstCLM) p‖ *
            (Real.exp ((α : ℝ) * |p.2|) * ‖iteratedFDeriv ℝ (m - i) (ψ.eval ∘ sndCLM) p‖) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * ((2 * Real.pi) ^ i * ‖fstCLM‖ ^ i) *
            (‖sndCLM‖ ^ (m - i) * Mval) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 := fstCLM.norm_iteratedFDeriv_comp_right_le he_sm p (i := i)
          (WithTop.coe_le_coe.2 le_top)
        have h1' : ‖iteratedFDeriv ℝ i (efun ∘ fstCLM) p‖ ≤ (2 * Real.pi) ^ i * ‖fstCLM‖ ^ i := by
          have hbd := ExpSchwartzReal.norm_iteratedFDeriv_exp_I_mul_le (2 * Real.pi) i (fstCLM p)
          rw [abs_of_pos (by positivity : 0 < 2 * Real.pi)] at hbd
          exact h1.trans (mul_le_mul_of_nonneg_right hbd (by positivity))
        have h2 := sndCLM.norm_iteratedFDeriv_comp_right_le ψ.contDiff_eval p (i := m - i)
          (WithTop.coe_le_coe.2 le_top)
        have hmem : (α, m - i) ∈ s :=
          Finset.mem_image.mpr ⟨m - i, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le m i)),
            rfl⟩
        have hψ_bd : Real.exp ((α : ℝ) * |p.2|) * ‖iteratedFDeriv ℝ (m - i) ψ.eval p.2‖ ≤ Mval := by
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
          exact (norm_iteratedDeriv_slice_le ψ α (m - i) Fin.elim0 p.2).trans
            ((Finset.le_sup (f := ExpSchwartzTorusReal.seminormFamily ℂ 0 Unit) hmem) ψ)
        have h2' : Real.exp ((α : ℝ) * |p.2|) * ‖iteratedFDeriv ℝ (m - i) (ψ.eval ∘ sndCLM) p‖ ≤
            ‖sndCLM‖ ^ (m - i) * Mval := by
          calc Real.exp ((α : ℝ) * |p.2|) * ‖iteratedFDeriv ℝ (m - i) (ψ.eval ∘ sndCLM) p‖
              ≤ Real.exp ((α : ℝ) * |p.2|) *
                  (‖iteratedFDeriv ℝ (m - i) ψ.eval p.2‖ * ‖sndCLM‖ ^ (m - i)) :=
                mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
            _ = ‖sndCLM‖ ^ (m - i) *
                  (Real.exp ((α : ℝ) * |p.2|) * ‖iteratedFDeriv ℝ (m - i) ψ.eval p.2‖) := by ring
            _ ≤ ‖sndCLM‖ ^ (m - i) * Mval := mul_le_mul_of_nonneg_left hψ_bd (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg _)) h2'
          (by positivity) (by positivity)
    _ = (C : ℝ) * Mval := by
        change _ = (∑ i ∈ Finset.range (m + 1),
          (m.choose i : ℝ) * ((2 * Real.pi) ^ i * ‖fstCLM‖ ^ i) * ‖sndCLM‖ ^ (m - i)) * Mval
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Continuous linear lift of `ψ : ExpSchwartzReal` to the $\chi|_{G_1}$-homogeneous function
`g * τ(e^u) ↦ χ(g) * ψ(u)` in `ExpSchwartzModulated M`. -/
def homogLiftCLM (χ : G →ₜ* Circle) : ExpSchwartzReal →L[ℂ] ExpSchwartzModulated M :=
  (stepCLM M (TorusHom.ofChar (restrictCharKerMod M χ))).comp liftChar1DCLM

theorem homogLiftCLM_toFun (χ : G →ₜ* Circle) (ψ : ExpSchwartzReal) (x : G) :
    (homogLiftCLM M χ ψ).toFun x =
      (χ ((M.logSplitEquiv x).1 : G) : ℂ) * ψ.eval (M.logMod x) := by
  change evalTorusReal (liftChar1DFun ψ)
    ((TorusHom.ofChar (restrictCharKerMod M χ)).proj (M.logSplitEquiv x).1) (M.logMod x) = _
  let z : Fin 1 → ℝ := torusLift ((TorusHom.ofChar (restrictCharKerMod M χ)).proj
    (M.logSplitEquiv x).1)
  have hmk : (TorusHom.ofChar (restrictCharKerMod M χ)).proj (M.logSplitEquiv x).1 =
      Multiplicative.ofAdd (fun i ↦ (z i : UnitAddCircle)) := (mk_torusLift _).symm
  rw [hmk, evalTorusReal_mk]
  change Complex.exp ((2 * Real.pi * z 0 : ℝ) * Complex.I) * ψ.eval (M.logMod x) = _
  congr 1
  have hz0 : (z 0 : UnitAddCircle) =
      Multiplicative.toAdd (circleMulEquivUnitAddCircle (χ ((M.logSplitEquiv x).1 : G))) := by
    have h1 := congrArg (fun t : Multiplicative (UnitAddTorus (Fin 1)) ↦ (Multiplicative.toAdd t) 0)
      hmk
    exact h1.symm
  have htc : AddCircle.toCircle (z 0 : UnitAddCircle) = χ ((M.logSplitEquiv x).1 : G) := by
    rw [hz0, ← circleMulEquivUnitAddCircle_symm_apply, circleMulEquivUnitAddCircle.symm_apply_apply]
  rw [← htc]
  have hf := fourier_coe_apply (T := (1 : ℝ)) (n := 1) (x := z 0)
  rw [fourier_one] at hf
  rw [hf]
  congr 1; push_cast; ring

theorem homogLiftCLM_mem_isotypic (χ : G →ₜ* Circle) (ψ : ExpSchwartzReal) :
    homogLiftCLM M χ ψ ∈ isotypicSubmodule M χ := fun g x ↦ by
  rw [homogLiftCLM_toFun, homogLiftCLM_toFun, M.logSplitEquiv_kerMod_mul,
    M.logMod_mul, M.logMod_of_mem_kerMod, zero_add]
  change (χ ((g : G) * ((M.logSplitEquiv x).1 : G)) : ℂ) * ψ.eval (M.logMod x) = _
  rw [map_mul, Circle.coe_mul, mul_assoc]

omit [T2Space G] in
private theorem logSplitEquiv_expSec_fst (u : ℝ) : (M.logSplitEquiv (M.expSec u)).1 = 1 := by
  have h := congrArg Prod.fst (M.logSplitEquiv.apply_symm_apply (1, u))
  simpa only [M.logSplitEquiv_symm_apply, Subgroup.coe_one, one_mul] using h

/-- Continuous linear restriction `f ↦ (u ↦ f (M.expSec u))` from `ExpSchwartzModulated M` to
`ExpSchwartzReal`. -/
def restrictSecCLM : ExpSchwartzModulated M →L[ℂ] ExpSchwartzReal := by
  let lm : ExpSchwartzModulated M →ₗ[ℂ] ExpSchwartzReal :=
    { toFun := fun f ↦
        ExpSchwartzReal.mk1D (fun u ↦ f.toFun (M.expSec u))
          (by
            obtain ⟨L, F, hF⟩ := f.exists_factor'
            have heq : (fun u : ℝ ↦ f.toFun (M.expSec u)) =
                fun u ↦ F.toFun 0 () u := funext fun u ↦ by
              rw [hF (M.expSec u), M.logMod_expSec, logSplitEquiv_expSec_fst M u, map_one]
              have h0 : (1 : Multiplicative (UnitAddTorus (Fin L.dim))) =
                  Multiplicative.ofAdd (fun i : Fin L.dim ↦ (((0 : Fin L.dim → ℝ) i) :
                    UnitAddCircle)) := by
                apply Multiplicative.toAdd.injective; ext i; rfl
              rw [h0, evalTorusReal_mk]
            rw [heq]
            exact (F.smooth' ()).comp (contDiff_const.prodMk contDiff_id))
          (fun α m ↦ by
            obtain ⟨L, F, hF⟩ := f.exists_factor'
            have heq : (fun u : ℝ ↦ f.toFun (M.expSec u)) =
                fun u ↦ F.toFun 0 () u := funext fun u ↦ by
              rw [hF (M.expSec u), M.logMod_expSec, logSplitEquiv_expSec_fst M u, map_one]
              have h0 : (1 : Multiplicative (UnitAddTorus (Fin L.dim))) =
                  Multiplicative.ofAdd (fun i : Fin L.dim ↦ (((0 : Fin L.dim → ℝ) i) :
                    UnitAddCircle)) := by
                apply Multiplicative.toAdd.injective; ext i; rfl
              rw [h0, evalTorusReal_mk]
            rw [heq]
            refine ⟨ExpSchwartzTorusReal.seminorm ℂ L.dim Unit α m F, fun u ↦ ?_⟩
            rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
            exact norm_iteratedDeriv_slice_le F α m 0 u)
      map_add' := fun _ _ ↦ ExpSchwartzReal.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ ExpSchwartzReal.ext fun _ ↦ rfl }
  refine ContinuousLinearMap.mk lm ?_
  exact (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
    (fun L : TorusHom M.kerMod ↦ (stepMap M L).restrictScalars ℝ) lm).mpr fun L ↦ by
    let restrictStep : ExpSchwartzTorusReal L.dim Unit →L[ℂ] ExpSchwartzReal :=
      ExpSchwartzTorusReal.pullbackShearCLM (0 : (Fin 0 → ℝ) →L[ℝ] (Fin L.dim → ℝ))
        (fun _ ↦ ⟨0, funext fun _ ↦ by simp⟩) 0 0 id 0
    have hEq : (lm ∘ fun F : ExpSchwartzTorusReal L.dim Unit ↦ stepMap M L F) = restrictStep :=
      funext fun F ↦ ExpSchwartzReal.ext fun u ↦ by
        change evalTorusReal F (L.proj (M.logSplitEquiv (M.expSec u)).1) (M.logMod (M.expSec u)) = _
        rw [logSplitEquiv_expSec_fst M u, M.logMod_expSec, map_one]
        have h0 : (1 : Multiplicative (UnitAddTorus (Fin L.dim))) =
            Multiplicative.ofAdd (fun i : Fin L.dim ↦ (((0 : Fin L.dim → ℝ) i) :
              UnitAddCircle)) := by
          apply Multiplicative.toAdd.injective; ext i; rfl
        rw [h0, evalTorusReal_mk]
        change F.toFun 0 () u = (restrictStep F).toFun Fin.elim0 () u
        simp [restrictStep]
    change Continuous (lm ∘ fun F : ExpSchwartzTorusReal L.dim Unit ↦ stepMap M L F)
    rw [hEq]
    exact restrictStep.continuous

@[simp] theorem restrictSecCLM_eval (f : ExpSchwartzModulated M) (u : ℝ) :
    (restrictSecCLM M f).eval u = f.toFun (M.expSec u) := rfl

/-- Linear topological equivalence
$H^0(\chi|_{G_1}, \mathcal{S}_E(G)) \simeq_L \mathcal{S}_E(\mathbb{R})$ induced by pullback along
the logarithmic section $u \mapsto \tau(e^u)$. -/
def isotypicEquivExpSchwartzReal (χ : G →ₜ* Circle) :
    isotypicSubmodule M χ ≃L[ℂ] ExpSchwartzReal :=
  ContinuousLinearEquiv.equivOfInverse
    ((restrictSecCLM M).comp (isotypicSubmodule M χ).subtypeL)
    ((homogLiftCLM M χ).codRestrict (isotypicSubmodule M χ) (homogLiftCLM_mem_isotypic M χ))
    (fun f ↦ Subtype.ext <| ext fun x ↦ by
      change (homogLiftCLM M χ (restrictSecCLM M f.1)).toFun x = f.1.toFun x
      rw [homogLiftCLM_toFun, restrictSecCLM_eval,
        ← f.2 (M.logSplitEquiv x).1 (M.expSec (M.logMod x))]
      congr 1
      have hrec := M.logSplitEquiv.symm_apply_apply x
      simpa only [M.logSplitEquiv_symm_apply, M.logSplitEquiv_snd] using hrec)
    (fun ψ ↦ ExpSchwartzReal.ext fun u ↦ by
      change (homogLiftCLM M χ ψ).toFun (M.expSec u) = ψ.eval u
      rw [homogLiftCLM_toFun, M.logMod_expSec, logSplitEquiv_expSec_fst M u]
      simp)

/-- Linear topological equivalence
$H^0(\chi|_{G_1}, \mathcal{S}_E(G)) \simeq_L \mathcal{S}_E(\mathbb{R}_{>0})$ (Theorem D.3.3.7(1)),
showing in particular that $H^0(\chi|_{G_1}, \mathcal{S}_E(G))$ is a Fréchet space. -/
def isotypicEquivExpSchwartzPos (χ : G →ₜ* Circle) :
    isotypicSubmodule M χ ≃L[ℂ] ExpSchwartzPos :=
  (isotypicEquivExpSchwartzReal M χ).trans expSchwartzPosEquivReal.symm

/-- The continuous $G_1$-isotypic Haar projection $\Phi_{\chi|_{G_1}} : \mathcal{S}_E(G) \to
\mathcal{S}_E(G)$ defined by
$(\Phi_{\chi|_{G_1}} f)(x) = \int_{G_1} \chi(g)^{-1} f(g x) \, d\mu_{G_1}(g)$. -/
def isotypicProjCLM [MeasurableSpace M.kerMod] [BorelSpace M.kerMod] (χ : G →ₜ* Circle) :
    ExpSchwartzModulated M →L[ℂ] ExpSchwartzModulated M := by
  let χ₁ : M.kerMod →ₜ* Circle := restrictCharKerMod M χ
  let avgLM : ExpSchwartzModulated M →ₗ[ℂ] ExpSchwartzReal :=
    { toFun := fun f ↦
        ExpSchwartzReal.mk1D
          (fun u ↦ ∫ g : M.kerMod, (((χ₁ g)⁻¹ : Circle) : ℂ) * f.toFun ((g : G) * M.expSec u)
            ∂(TauCeti.haarProb M.kerMod))
          (by
            obtain ⟨L, F, hF⟩ := f.exists_factor'
            have heq : (fun u : ℝ ↦ ∫ g : M.kerMod, (((χ₁ g)⁻¹ : Circle) : ℂ) *
                f.toFun ((g : G) * M.expSec u) ∂(TauCeti.haarProb M.kerMod)) =
                haarAvgFun L.proj χ₁ F := funext fun u ↦ integral_congr_ae <|
              Eventually.of_forall fun g ↦ by
                dsimp only
                congr 1
                rw [hF ((g : G) * M.expSec u), M.logSplitEquiv_kerMod_mul, M.logMod_mul,
                  M.logMod_of_mem_kerMod, zero_add, M.logMod_expSec, logSplitEquiv_expSec_fst M u,
                  mul_one]
                rfl
            rw [heq]
            exact contDiff_haarAvgFun L.proj χ₁ F)
          (fun α m ↦ by
            obtain ⟨L, F, hF⟩ := f.exists_factor'
            have heq : (fun u : ℝ ↦ ∫ g : M.kerMod, (((χ₁ g)⁻¹ : Circle) : ℂ) *
                f.toFun ((g : G) * M.expSec u) ∂(TauCeti.haarProb M.kerMod)) =
                haarAvgFun L.proj χ₁ F := funext fun u ↦ integral_congr_ae <|
              Eventually.of_forall fun g ↦ by
                dsimp only
                congr 1
                rw [hF ((g : G) * M.expSec u), M.logSplitEquiv_kerMod_mul, M.logMod_mul,
                  M.logMod_of_mem_kerMod, zero_add, M.logMod_expSec, logSplitEquiv_expSec_fst M u,
                  mul_one]
                rfl
            rw [heq]
            exact ⟨ExpSchwartzTorusReal.seminorm ℂ L.dim Unit α m F,
              haarAvgFun_decay_bound L.proj χ₁ F α m⟩)
      map_add' := fun f₁ f₂ ↦ ExpSchwartzReal.ext fun u ↦ by
        have hint : ∀ f : ExpSchwartzModulated M,
            Integrable (fun g : M.kerMod ↦ (((χ₁ g)⁻¹ : Circle) : ℂ) *
              f.toFun ((g : G) * M.expSec u)) (TauCeti.haarProb M.kerMod) := fun f ↦ by
          obtain ⟨L, F, hF⟩ := f.exists_factor'
          have hcont : Continuous (fun g : M.kerMod ↦ (((χ₁ g)⁻¹ : Circle) : ℂ) *
              f.toFun ((g : G) * M.expSec u)) := by
            have hf_cont : Continuous (fun g : M.kerMod ↦ f.toFun ((g : G) * M.expSec u)) := by
              have heq : (fun g : M.kerMod ↦ f.toFun ((g : G) * M.expSec u)) =
                  fun g ↦ F.toFun (torusLift (L.proj g)) () u := funext fun g ↦ by
                rw [hF ((g : G) * M.expSec u), M.logSplitEquiv_kerMod_mul, M.logMod_mul,
                  M.logMod_of_mem_kerMod, zero_add, M.logMod_expSec, logSplitEquiv_expSec_fst M u,
                  mul_one]
                rfl
              rw [heq]
              exact (continuous_iteratedDeriv_torusLift F 0).comp
                (L.proj.continuous.prodMk continuous_const)
            exact (continuous_subtype_val.comp χ₁.continuous.inv).mul hf_cont
          exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        change (∫ g : M.kerMod, (((χ₁ g)⁻¹ : Circle) : ℂ) *
          (f₁.toFun ((g : G) * M.expSec u) + f₂.toFun ((g : G) * M.expSec u))
          ∂(TauCeti.haarProb M.kerMod)) = _ + _
        simp_rw [mul_add]
        exact integral_add (hint f₁) (hint f₂)
      map_smul' := fun c f ↦ ExpSchwartzReal.ext fun u ↦ by
        change (∫ g : M.kerMod, (((χ₁ g)⁻¹ : Circle) : ℂ) *
          (c * f.toFun ((g : G) * M.expSec u)) ∂(TauCeti.haarProb M.kerMod)) = c * _
        simp_rw [← mul_assoc, mul_comm _ c, mul_assoc]
        exact integral_const_mul c _ }
  have havg_cont : Continuous avgLM :=
    (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
      (fun L : TorusHom M.kerMod ↦ (stepMap M L).restrictScalars ℝ) avgLM).mpr fun L ↦ by
      have hEq : (avgLM ∘ fun F : ExpSchwartzTorusReal L.dim Unit ↦ stepMap M L F) =
          haarAvgCLM L.proj χ₁ := funext fun F ↦ ExpSchwartzReal.ext fun u ↦
        integral_congr_ae <| Eventually.of_forall fun g ↦ by
          change (((χ₁ g)⁻¹ : Circle) : ℂ) * evalTorusReal F
            (L.proj (M.logSplitEquiv ((g : G) * M.expSec u)).1)
            (M.logMod ((g : G) * M.expSec u)) = _
          rw [M.logSplitEquiv_kerMod_mul, M.logMod_mul, M.logMod_of_mem_kerMod, zero_add,
            M.logMod_expSec, logSplitEquiv_expSec_fst M u, mul_one]
          rfl
      change Continuous (avgLM ∘ fun F : ExpSchwartzTorusReal L.dim Unit ↦ stepMap M L F)
      rw [hEq]
      exact (haarAvgCLM L.proj χ₁).continuous
  exact (homogLiftCLM M χ).comp ⟨avgLM, havg_cont⟩

/-- Integral formula for the $G_1$-isotypic Haar projection $\Phi_{\chi|_{G_1}}$. -/
theorem isotypicProjCLM_toFun [MeasurableSpace M.kerMod] [BorelSpace M.kerMod]
    (χ : G →ₜ* Circle) (f : ExpSchwartzModulated M) (x : G) :
    (isotypicProjCLM M χ f).toFun x =
      ∫ g : M.kerMod, (((χ (g : G))⁻¹ : Circle) : ℂ) * f.toFun ((g : G) * x)
        ∂(TauCeti.haarProb M.kerMod) := by
  let h : M.kerMod := (M.logSplitEquiv x).1
  have hrec : x = (h : G) * M.expSec (M.logMod x) := by
    have hr := M.logSplitEquiv.symm_apply_apply x
    simpa only [M.logSplitEquiv_symm_apply, M.logSplitEquiv_snd] using hr.symm
  have h1 : (isotypicProjCLM M χ f).toFun x =
      (χ (h : G) : ℂ) * ∫ g : M.kerMod, (((χ (g : G))⁻¹ : Circle) : ℂ) *
        f.toFun ((g : G) * M.expSec (M.logMod x)) ∂(TauCeti.haarProb M.kerMod) := by
    change (homogLiftCLM M χ _).toFun x = _
    rw [homogLiftCLM_toFun]
    rfl
  rw [h1, ← integral_const_mul]
  have hinv := integral_mul_right_eq_self (μ := TauCeti.haarProb M.kerMod)
    (fun g : M.kerMod ↦ (((χ (g : G))⁻¹ : Circle) : ℂ) * f.toFun ((g : G) * x)) h⁻¹
  rw [← hinv]
  refine integral_congr_ae <| Eventually.of_forall fun g ↦ ?_
  dsimp only
  have hmul : (((g * h⁻¹ : M.kerMod) : G)) * x = (g : G) * M.expSec (M.logMod x) := by
    nth_rw 1 [hrec]
    rw [Subgroup.coe_mul, Subgroup.coe_inv]
    group
  have hch : (((χ (((g * h⁻¹ : M.kerMod) : G)))⁻¹ : Circle) : ℂ) =
      (χ (h : G) : ℂ) * (((χ (g : G))⁻¹ : Circle) : ℂ) := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, mul_inv, inv_inv, Circle.coe_mul,
      mul_comm]
  rw [hmul, hch, mul_assoc]

theorem isotypicProjCLM_mem [MeasurableSpace M.kerMod] [BorelSpace M.kerMod]
    (χ : G →ₜ* Circle) (f : ExpSchwartzModulated M) :
    isotypicProjCLM M χ f ∈ isotypicSubmodule M χ :=
  homogLiftCLM_mem_isotypic M χ _

theorem isotypicProjCLM_eq_self_of_mem [MeasurableSpace M.kerMod] [BorelSpace M.kerMod]
    (χ : G →ₜ* Circle) {f : ExpSchwartzModulated M} (hf : f ∈ isotypicSubmodule M χ) :
    isotypicProjCLM M χ f = f := by
  ext x
  rw [isotypicProjCLM_toFun]
  have hinteg : (fun g : M.kerMod ↦ (((χ (g : G))⁻¹ : Circle) : ℂ) * f.toFun ((g : G) * x)) =
      fun _ ↦ f.toFun x := funext fun g ↦ by
    rw [hf g x, ← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]
  rw [hinteg, integral_const, probReal_univ, one_smul]

/-- The range of `isotypicProjCLM M χ` is precisely `isotypicSubmodule M χ`. -/
theorem range_isotypicProjCLM [MeasurableSpace M.kerMod] [BorelSpace M.kerMod]
    (χ : G →ₜ* Circle) :
    LinearMap.range (isotypicProjCLM M χ).toLinearMap = isotypicSubmodule M χ := by
  ext f
  refine ⟨?_, fun hf ↦ ⟨f, isotypicProjCLM_eq_self_of_mem M χ hf⟩⟩
  rintro ⟨f₀, rfl⟩
  exact isotypicProjCLM_mem M χ f₀

/-- `isotypicProjCLM M χ` is idempotent. -/
theorem isotypicProjCLM_idem [MeasurableSpace M.kerMod] [BorelSpace M.kerMod]
    (χ : G →ₜ* Circle) (f : ExpSchwartzModulated M) :
    isotypicProjCLM M χ (isotypicProjCLM M χ f) = isotypicProjCLM M χ f :=
  isotypicProjCLM_eq_self_of_mem M χ (isotypicProjCLM_mem M χ f)

/-- The difference operator $P_\gamma$ commutes with the $G_1$-isotypic projection
$\Phi_{\chi|_{G_1}}$ (Proposition 4.5.1.1(6)). -/
theorem isotypicProjCLM_comp_diffOpCLM [MeasurableSpace M.kerMod] [BorelSpace M.kerMod]
    (χ : G →ₜ* Circle) (γ : G) :
    (isotypicProjCLM M χ).comp (diffOpCLM M γ) = (diffOpCLM M γ).comp (isotypicProjCLM M χ) := by
  ext f x
  simp only [ContinuousLinearMap.comp_apply, diffOpCLM_toFun, isotypicProjCLM_toFun]
  have hint : ∀ (a : G), Integrable (fun g : M.kerMod ↦ (((χ (g : G))⁻¹ : Circle) : ℂ) *
      f.toFun ((g : G) * a)) (TauCeti.haarProb M.kerMod) := fun a ↦ by
    let f' : ExpSchwartzModulated M := leftTranslateCLM M a f
    obtain ⟨L, F, hF⟩ := f'.exists_factor'
    have hcont : Continuous (fun g : M.kerMod ↦ (((χ (g : G))⁻¹ : Circle) : ℂ) *
        f.toFun ((g : G) * a)) := by
      have hf_cont : Continuous (fun g : M.kerMod ↦ f.toFun ((g : G) * a)) := by
        have heq : (fun g : M.kerMod ↦ f.toFun ((g : G) * a)) =
            fun g ↦ F.toFun (torusLift (L.proj g)) () 0 := funext fun g ↦ by
          have hf' : f.toFun ((g : G) * a) = f'.toFun (g : G) := by
            simp [f', mul_comm]
          rw [hf', hF (g : G), M.logMod_of_mem_kerMod]
          have hfst : (M.logSplitEquiv (g : G)).1 = g := by
            apply Subtype.ext
            have hg : M.mod (g : G) = 1 := M.mem_kerMod_iff.mp g.2
            simp [M.logSplitEquiv_fst, M.coe_splitEquiv_fst, hg]
          rw [hfst]; rfl
        rw [heq]
        exact (continuous_iteratedDeriv_torusLift F 0).comp
          (L.proj.continuous.prodMk continuous_const)
      exact (continuous_subtype_val.comp (χ.continuous.comp continuous_subtype_val).inv).mul hf_cont
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsub : (fun g : M.kerMod ↦ (((χ (g : G))⁻¹ : Circle) : ℂ) *
      (f.toFun ((g : G) * x) - f.toFun (γ * ((g : G) * x)))) =
      fun g : M.kerMod ↦ (((χ (g : G))⁻¹ : Circle) : ℂ) * f.toFun ((g : G) * x) -
        (((χ (g : G))⁻¹ : Circle) : ℂ) * f.toFun ((g : G) * (γ * x)) := funext fun g ↦ by
    rw [mul_sub, mul_left_comm γ (g : G) x]
  rw [hsub]
  exact integral_sub (hint x) (hint (γ * x))

end IsotypicTheory

end ExpSchwartzModulated

end PeriodicSchauder
