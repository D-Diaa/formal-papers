module

public import PaperLib.Analysis.Bifurcation.CrandallRabinowitz
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import TauCeti.Analysis.Calculus.FDeriv.Submodule

/-!
# The Equivariant Branching Lemma and Symmetric Axial Subspaces

Equivariant bifurcation theory built on `PaperLib.Analysis.Bifurcation.CrandallRabinowitz`:
fixed-point subspaces $E^\Sigma$, local equivariance `IsEquivariantOn`, restricted maps
`fixedRestrict`, Reynolds averaging, the Banach and finite-dimensional **Equivariant Branching
Lemma** (Golubitsky–Stewart–Schaeffer), the $S_{V_o}$ action on $\mathbf{1}_{V_o}^\perp \subset
\ell^2(V_o)$ with axial subspaces for $\mathrm{Stab}(A)$, and positive and sharpness witnesses.

## Main declarations

- `Bifurcation.fixedSubspace`, `Bifurcation.IsEquivariantOn`, `Bifurcation.fixedRestrict`,
  `Bifurcation.contDiffOn_fixedRestrict`, `Bifurcation.spatialFDeriv_fixedRestrict`,
  `Bifurcation.deriv_spatialFDeriv_fixedRestrict`, `Bifurcation.reynoldsProj`,
  `Bifurcation.map_range_spatialFDeriv_fixedRestrict`, `Bifurcation.exists_equivariant_branching`,
  `Bifurcation.zeroSumSubspace`, `Bifurcation.permZeroSumRep`, `Bifurcation.setStabilizer`,
  `Bifurcation.axialVec`, `Bifurcation.fixedSubspace_setStabilizer_eq_span_axialVec`,
  `Bifurcation.exists_equivariant_branching_symmPitchfork`,
  `Bifurcation.sharpness_symmObstruction_no_nontrivial_branch`.
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace Bifurcation

/-! ### 1. Fixed-Point Subspaces, Equivariance, and Fixed-Point Restrictions -/

section FixedPointAndEquivariance
variable {G E Y : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **fixed-point subspace** $E^\Sigma = \{x \in E \mid \forall g \in \Sigma,\, \rho(g) x =
x\}$ of a continuous linear action $\rho : G \to \mathrm{GL}(E)$ for $\Sigma \le G$. -/
def fixedSubspace (ρ : G →* (E ≃L[ℝ] E)) (H : Subgroup G) : Submodule ℝ E where
  carrier := {x : E | ∀ g ∈ H, ρ g x = x}
  add_mem' hx hy g hg := by simp [map_add, hx g hg, hy g hg]
  zero_mem' g _ := by simp
  smul_mem' c x hx g hg := by simp [map_smul, hx g hg]

/-- Carrier characterization of `Bifurcation.fixedSubspace`. -/
theorem fixedSubspace_def (ρ : G →* (E ≃L[ℝ] E)) (H : Subgroup G) :
    (fixedSubspace ρ H : Set E) = {x : E | ∀ g ∈ H, ρ g x = x} := by rfl

/-- Membership characterization for `Bifurcation.fixedSubspace`. -/
@[simp, grind =] theorem mem_fixedSubspace_iff {ρ : G →* (E ≃L[ℝ] E)} {H : Subgroup G} {x : E} :
    x ∈ fixedSubspace ρ H ↔ ∀ g ∈ H, ρ g x = x := by rfl

/-- Every fixed-point subspace `fixedSubspace ρ H` is closed in $E$. -/
theorem isClosed_fixedSubspace (ρ : G →* (E ≃L[ℝ] E)) (H : Subgroup G) :
    IsClosed (fixedSubspace ρ H : Set E) := by
  rw [show (fixedSubspace ρ H : Set E) = ⋂ g : H, {x : E | ρ g.1 x = x} by ext x; simp]
  exact isClosed_iInter fun g ↦ isClosed_eq (ρ g.1).continuous continuous_id

/-- When $E$ is a real Banach space, `fixedSubspace ρ H` is a complete normed space. -/
instance instCompleteSpaceFixedSubspace [CompleteSpace E] (ρ : G →* (E ≃L[ℝ] E))
    (H : Subgroup G) : CompleteSpace (fixedSubspace ρ H) :=
  (isClosed_fixedSubspace ρ H).completeSpace_coe

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Local **equivariance** `IsEquivariantOn F U ρ σ H`: $F(\mu, \rho(g) x) = \sigma(g) F(\mu, x)$
whenever $(\mu, x), (\mu, \rho(g) x) \in U$ and $g \in \Sigma$. -/
def IsEquivariantOn (F : ℝ × E → Y) (U : Set (ℝ × E)) (ρ : G →* (E ≃L[ℝ] E))
    (σ : G →* (Y ≃L[ℝ] Y)) (H : Subgroup G) : Prop :=
  ∀ g ∈ H, ∀ μ x, (μ, x) ∈ U → (μ, ρ g x) ∈ U → F (μ, ρ g x) = σ g (F (μ, x))

/-- Definitional unfolding of `Bifurcation.IsEquivariantOn`. -/
theorem isEquivariantOn_def (F : ℝ × E → Y) (U : Set (ℝ × E)) (ρ : G →* (E ≃L[ℝ] E))
    (σ : G →* (Y ≃L[ℝ] Y)) (H : Subgroup G) :
    IsEquivariantOn F U ρ σ H =
      (∀ g ∈ H, ∀ μ x, (μ, x) ∈ U → (μ, ρ g x) ∈ U → F (μ, ρ g x) = σ g (F (μ, x))) := by rfl

/-- Logical unfolding of `Bifurcation.IsEquivariantOn`. -/
@[simp, grind =] theorem isEquivariantOn_iff {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {ρ : G →* (E ≃L[ℝ] E)} {σ : G →* (Y ≃L[ℝ] Y)} {H : Subgroup G} :
    IsEquivariantOn F U ρ σ H ↔
      ∀ g ∈ H, ∀ μ x, (μ, x) ∈ U → (μ, ρ g x) ∈ U → F (μ, ρ g x) = σ g (F (μ, x)) := by rfl

/-- Local equivariance restricts to any subset $V \subseteq U$. -/
theorem IsEquivariantOn.mono {F : ℝ × E → Y} {U V : Set (ℝ × E)}
    {ρ : G →* (E ≃L[ℝ] E)} {σ : G →* (Y ≃L[ℝ] Y)} {H : Subgroup G}
    (hEq : IsEquivariantOn F U ρ σ H) (hVU : V ⊆ U) : IsEquivariantOn F V ρ σ H :=
  fun g hg μ x hx hgx ↦ hEq g hg μ x (hVU hx) (hVU hgx)

/-- Any map equivariant on $U$ maps $U \cap (\mathbb{R} \times E^\Sigma)$ into $Y^\Sigma$. -/
theorem apply_mem_fixedSubspace_of_isEquivariantOn {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {ρ : G →* (E ≃L[ℝ] E)} {σ : G →* (Y ≃L[ℝ] Y)} {H : Subgroup G}
    (hEq : IsEquivariantOn F U ρ σ H) {μ : ℝ} {x : E} (hU : (μ, x) ∈ U)
    (hx : x ∈ fixedSubspace ρ H) : F (μ, x) ∈ fixedSubspace σ H := by
  intro g hg; have hgx : ρ g x = x := hx g hg
  simpa [hgx] using (hEq g hg μ x hU (by simpa [hgx] using hU)).symm

/-- Restriction of $F : \mathbb{R} \times E \to Y$ to $\mathbb{R} \times E^\Sigma \to Y^\Sigma$,
agreeing with $F$ whenever $F(\mu, x) \in Y^\Sigma$ and defaulting to $0$ otherwise. -/
noncomputable def fixedRestrict (F : ℝ × E → Y) (ρ : G →* (E ≃L[ℝ] E))
    (σ : G →* (Y ≃L[ℝ] Y)) (H : Subgroup G) (q : ℝ × fixedSubspace ρ H) :
    fixedSubspace σ H := by
  classical
  exact if h : F (q.1, (q.2 : E)) ∈ fixedSubspace σ H then ⟨F (q.1, (q.2 : E)), h⟩ else 0

/-- Definitional unfolding of `Bifurcation.fixedRestrict` inside $Y$. -/
theorem fixedRestrict_def (F : ℝ × E → Y) (ρ : G →* (E ≃L[ℝ] E))
    (σ : G →* (Y ≃L[ℝ] Y)) (H : Subgroup G) (q : ℝ × fixedSubspace ρ H) :
    (fixedRestrict F ρ σ H q : Y) = (by
      classical
      exact if F (q.1, (q.2 : E)) ∈ fixedSubspace σ H then F (q.1, (q.2 : E)) else 0) := by
  classical
  simp only [fixedRestrict]; split_ifs <;> rfl

/-- Evaluation of `fixedRestrict` when $F(\mu, x)$ lies in $Y^\Sigma$. -/
theorem fixedRestrict_apply_of_mem_fixedSubspace {F : ℝ × E → Y} {ρ : G →* (E ≃L[ℝ] E)}
    {σ : G →* (Y ≃L[ℝ] Y)} {H : Subgroup G} {q : ℝ × fixedSubspace ρ H}
    (hmem : F (q.1, (q.2 : E)) ∈ fixedSubspace σ H) :
    (fixedRestrict F ρ σ H q : Y) = F (q.1, (q.2 : E)) := by
  classical
  rw [fixedRestrict_def]; split_ifs; rfl

/-- Evaluation of `fixedRestrict` on $U \cap (\mathbb{R} \times E^\Sigma)$ under
`IsEquivariantOn F U ρ σ H`. -/
theorem fixedRestrict_apply_of_mem {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {ρ : G →* (E ≃L[ℝ] E)} {σ : G →* (Y ≃L[ℝ] Y)} {H : Subgroup G}
    (hEq : IsEquivariantOn F U ρ σ H) {q : ℝ × fixedSubspace ρ H}
    (hq : (q.1, (q.2 : E)) ∈ U) :
    (fixedRestrict F ρ σ H q : Y) = F (q.1, (q.2 : E)) :=
  fixedRestrict_apply_of_mem_fixedSubspace
    (apply_mem_fixedSubspace_of_isEquivariantOn hEq hq q.2.2)

/-- If $F(\mu, 0) = 0$, then `fixedRestrict F ρ σ H (μ, 0) = 0`. -/
theorem fixedRestrict_apply_zero_of_eq_zero {F : ℝ × E → Y} {ρ : G →* (E ≃L[ℝ] E)}
    {σ : G →* (Y ≃L[ℝ] Y)} {H : Subgroup G} {μ : ℝ} (h0 : F (μ, 0) = 0) :
    fixedRestrict F ρ σ H (μ, 0) = 0 := by
  apply Subtype.ext; rw [fixedRestrict_apply_of_mem_fixedSubspace] <;> simp [h0]

end FixedPointAndEquivariance

/-! ### 2. Smoothness and Derivatives on Fixed-Point Subspaces -/

section SmoothnessAndDerivatives
variable {D E Y : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma apply_mem_of_hasFTaylorSeriesUpToOn_open {S : Submodule ℝ Y}
    (hS : IsClosed (S : Set Y)) {W : Set D} (hW : IsOpen W) {m : ℕ}
    {g : D → Y} {q : D → FormalMultilinearSeries ℝ D Y}
    (hq : HasFTaylorSeriesUpToOn m g q W) (hg : ∀ x ∈ W, g x ∈ S)
    {k : ℕ} (hk : (k : WithTop ℕ∞) ≤ m) {x : D} (hx : x ∈ W) (v : Fin k → D) :
    q x k v ∈ S := by
  let R (j : ℕ) : Submodule ℝ (D [×j]→L[ℝ] Y) :=
    { carrier := {a | ∀ w, a w ∈ S}, zero_mem' := fun _ ↦ S.zero_mem
      add_mem' := fun ha hb w ↦ S.add_mem (ha w) (hb w)
      smul_mem' := fun c _ ha w ↦ S.smul_mem c (ha w) }
  have hR (j : ℕ) : IsClosed (R j : Set (D [×j]→L[ℝ] Y)) := by
    change IsClosed {a : D [×j]→L[ℝ] Y | ∀ w, a w ∈ S}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun w ↦ hS.preimage (continuous_eval_const w)
  induction k generalizing x with
  | zero => rw [hq.zero_eq' hx]; exact hg x hx
  | succ k ih =>
    have hkm : (k : WithTop ℕ∞) < m := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) hk
    have hev : ∀ᶠ y in 𝓝 x, q y k - q x k ∈ R k := by
      filter_upwards [hW.mem_nhds hx] with y hy
      exact (R k).sub_mem (ih (le_of_lt hkm) hy) (ih (le_of_lt hkm) hx)
    have hv := ((hq.fderivWithin k hkm x hx).hasFDerivAt
      (hW.mem_nhds hx)).apply_mem_of_eventually_sub_mem (hR k) hev (v 0)
    simpa only [ContinuousMultilinearMap.curryLeft_apply, Fin.cons_self_tail]
      using hv (Fin.tail v)

private lemma contDiffOn_codRestrict_of_isClosed {S : Submodule ℝ Y}
    (hS : IsClosed (S : Set Y)) {V : Set D} (hV : IsOpen V) {g : D → S} {n : ℕ∞}
    (hg : ContDiffOn ℝ n (fun x ↦ (g x : Y)) V) : ContDiffOn ℝ n g V := by
  classical
  rw [contDiffOn_iff_forall_nat_le]; intro m hm; apply contDiffOn_of_locally_contDiffOn
  intro x₀ hx₀
  obtain ⟨t, ht, q, hq⟩ :=
    contDiffWithinAt_nat.1 ((hg.of_le (WithTop.coe_le_coe.mpr hm)).contDiffWithinAt hx₀)
  obtain ⟨u, hu_open, hx₀u, hut⟩ := mem_nhdsWithin.1 ht
  let W := V ∩ u; have hW_open : IsOpen W := hV.inter hu_open
  have hqW := hq.mono ((Set.inter_subset_inter_left u (Set.subset_insert x₀ V)).trans
    (inter_comm u _ ▸ hut))
  have hQ (k : ℕ) (hk : k ≤ m) {x : D} (hx : x ∈ W) (v : Fin k → D) : q x k v ∈ S :=
    apply_mem_of_hasFTaylorSeriesUpToOn_open hS hW_open hqW (fun y _ ↦ (g y).2)
      (by exact_mod_cast hk) hx v
  let p : D → FormalMultilinearSeries ℝ D S := fun x k ↦
    if hx : x ∈ W then if hk : k ≤ m then (q x k).codRestrict S (hQ k hk hx) else 0 else 0
  let J (k : ℕ) : (D [×k]→L[ℝ] S) →ₗᵢ[ℝ] (D [×k]→L[ℝ] Y) :=
    { toLinearMap := (ContinuousLinearMap.compContinuousMultilinearMapL ℝ
        (fun _ : Fin k ↦ D) S Y S.subtypeL).toLinearMap
      norm_map' := S.subtypeₗᵢ.norm_compContinuousMultilinearMap }
  have hJp (k : ℕ) (hk : k ≤ m) {x : D} (hx : x ∈ W) : J k (p x k) = q x k := by
    ext v; change S.subtypeL (p x k v) = q x k v; simp [p, hx, hk]
  have hpW : HasFTaylorSeriesUpToOn m g p W := by
    refine ⟨fun x hx ↦ Subtype.ext ?_, fun k hk x hx ↦ ?_, fun k hk ↦ ?_⟩
    · change J 0 (p x 0) 0 = (S.subtypeL ∘ g) x
      rw [hJp 0 (Nat.zero_le m) hx]; exact congrArg (fun a ↦ a 0) (hqW.zero_eq' hx)
    · have hkm_nat : k ≤ m := by exact_mod_cast le_of_lt hk
      have hcont : ContinuousOn (fun y ↦ p y k) W :=
        ((J k).isEmbedding.continuousOn_iff (f := fun y ↦ p y k)).mpr
          ((hqW.cont k (le_of_lt hk)).congr fun y hy ↦ hJp k hkm_nat hy)
      have hderiv : HasFDerivWithinAt ((J k).toContinuousLinearMap ∘ fun y ↦ p y k)
          ((J k).toContinuousLinearMap.comp (p x (k + 1)).curryLeft) W x := by
        rw [show (J k).toContinuousLinearMap.comp (p x (k + 1)).curryLeft =
            (q x (k + 1)).curryLeft from by
          ext v w; exact congrArg (fun a : D [×(k + 1)]→L[ℝ] Y ↦ a (Fin.cons v w))
            (hJp (k + 1) (by exact_mod_cast ENat.add_one_natCast_le_withTop_of_lt hk) hx)]
        exact (hqW.fderivWithin k hk x hx).congr (fun y hy ↦ hJp k hkm_nat hy) (hJp k hkm_nat hx)
      exact (HasFDerivAt.of_comp_of_isEmbedding
        ((hcont.continuousWithinAt hx).continuousAt (hW_open.mem_nhds hx))
        (J k).toContinuousLinearMap.hasFDerivAt (J k).isEmbedding
        (hderiv.hasFDerivAt (hW_open.mem_nhds hx))
        (Eventually.of_forall fun _ ↦ rfl)).hasFDerivWithinAt
    · exact ((J k).isEmbedding.continuousOn_iff (f := fun y ↦ p y k)).mpr
        ((hqW.cont k hk).congr fun y hy ↦ hJp k (by exact_mod_cast hk) hy)
  exact ⟨u, hu_open, hx₀u, hpW.contDiffOn⟩

variable {G : Type*} [Group G]

/-- Smoothness transfer: if $F \in C^n(U, Y)$ ($n \in \mathbb{N}\cup\{\infty\}$) is
$\Sigma$-equivariant on open $U$, then `fixedRestrict F ρ σ H` is $C^n$ on the open preimage of
$U$ in $\mathbb{R} \times E^\Sigma$. -/
theorem contDiffOn_fixedRestrict {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {ρ : G →* (E ≃L[ℝ] E)} {σ : G →* (Y ≃L[ℝ] Y)} {H : Subgroup G}
    (hU : IsOpen U) (hEq : IsEquivariantOn F U ρ σ H) {n : ℕ∞} (hF : ContDiffOn ℝ n F U) :
    ContDiffOn ℝ n (fixedRestrict F ρ σ H)
      ((fun q : ℝ × fixedSubspace ρ H ↦ (q.1, (q.2 : E))) ⁻¹' U) := by
  let emb := (ContinuousLinearMap.id ℝ ℝ).prodMap (fixedSubspace ρ H).subtypeL
  exact contDiffOn_codRestrict_of_isClosed (isClosed_fixedSubspace σ H)
    (hU.preimage emb.continuous)
    ((hF.comp emb.contDiff.contDiffOn fun _ hq ↦ hq).congr fun q hq ↦
      fixedRestrict_apply_of_mem hEq hq)

/-- Spatial Fréchet derivative of `fixedRestrict F ρ σ H` at $(\mu, 0)$ equals the restriction of
$D_x F(\mu, 0)$ to $E^\Sigma$. -/
theorem spatialFDeriv_fixedRestrict {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {ρ : G →* (E ≃L[ℝ] E)} {σ : G →* (Y ≃L[ℝ] Y)} {H : Subgroup G}
    (hU : IsOpen U) {μ : ℝ} (hmem : (μ, (0 : E)) ∈ U) (hEq : IsEquivariantOn F U ρ σ H)
    (hF : DifferentiableAt ℝ F (μ, 0)) (v : fixedSubspace ρ H) :
    (spatialFDeriv (𝕜 := ℝ) (fixedRestrict F ρ σ H) 0 μ v : Y) =
      spatialFDeriv (𝕜 := ℝ) F 0 μ (v : E) := by
  let emb := (ContinuousLinearMap.id ℝ ℝ).prodMap (fixedSubspace ρ H).subtypeL
  have hV : IsOpen (emb ⁻¹' U) := hU.preimage emb.continuous
  have h0V : (μ, (0 : fixedSubspace ρ H)) ∈ emb ⁻¹' U := by simpa [emb] using hmem
  have hev : (fixedSubspace σ H).subtypeL ∘ fixedRestrict F ρ σ H =ᶠ[𝓝 (μ, 0)] F ∘ emb := by
    filter_upwards [hV.mem_nhds h0V] with q hq; exact fixedRestrict_apply_of_mem hEq hq
  have hFemb := hF.hasFDerivAt.comp (μ, (0 : fixedSubspace ρ H)) emb.hasFDerivAt
  have hmem_S : ∀ δ : ℝ × fixedSubspace ρ H, fderiv ℝ F (μ, 0) (emb δ) ∈ fixedSubspace σ H := by
    intro δ; refine hFemb.apply_mem_of_eventually_sub_mem (isClosed_fixedSubspace σ H) ?_ δ
    filter_upwards [hV.mem_nhds h0V] with q hq
    exact (fixedSubspace σ H).sub_mem (apply_mem_fixedSubspace_of_isEquivariantOn hEq hq q.2.2)
      (apply_mem_fixedSubspace_of_isEquivariantOn hEq hmem (fixedSubspace ρ H).zero_mem)
  let L := (fderiv ℝ F (μ, 0) ∘L emb).codRestrict (fixedSubspace σ H) hmem_S
  have hL : HasFDerivAt (fixedRestrict F ρ σ H) L (μ, 0) :=
    HasFDerivAt.of_comp_of_isEmbedding
      ((fixedSubspace σ H).subtypeₗᵢ.isEmbedding.continuousAt_iff.mpr
        (hFemb.continuousAt.congr hev.symm))
      (fixedSubspace σ H).subtypeL.hasFDerivAt (fixedSubspace σ H).subtypeₗᵢ.isEmbedding
      ((ContinuousLinearMap.ext fun _ ↦ rfl :
        (fixedSubspace σ H).subtypeL ∘L L = fderiv ℝ F (μ, 0) ∘L emb) ▸ hFemb) hev
  rw [spatialFDeriv_apply, hL.fderiv, spatialFDeriv_apply]; rfl

/-- Parameter derivative of the spatial linearization of `fixedRestrict F ρ σ H` at $\mu_0$
equals the restriction of $\partial_\mu D_x F(\mu_0, 0)$ to $E^\Sigma$. -/
theorem deriv_spatialFDeriv_fixedRestrict {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {ρ : G →* (E ≃L[ℝ] E)} {σ : G →* (Y ≃L[ℝ] Y)} {H : Subgroup G}
    (hU : IsOpen U) {μ₀ : ℝ} (hmem : (μ₀, (0 : E)) ∈ U) (hEq : IsEquivariantOn F U ρ σ H)
    (hF : ContDiffAt ℝ 2 F (μ₀, 0)) (v : fixedSubspace ρ H) :
    ((_root_.deriv (spatialFDeriv (𝕜 := ℝ) (fixedRestrict F ρ σ H) 0) μ₀) v : Y) =
      (_root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) μ₀) (v : E) := by
  obtain ⟨U₁, hU₁_nhds, hF₁⟩ := hF.contDiffOn (m := (2 : ℕ∞)) le_rfl (by simp)
  obtain ⟨W, hW_sub, hW_open, hmW⟩ := mem_nhds_iff.mp hU₁_nhds
  have hU'_open : IsOpen (U ∩ W) := hU.inter hW_open
  have hmU' : (μ₀, (0 : E)) ∈ U ∩ W := ⟨hmem, hmW⟩
  have hEq' : IsEquivariantOn F (U ∩ W) ρ σ H := hEq.mono inter_subset_left
  have hF' : ContDiffOn ℝ (2 : ℕ∞) F (U ∩ W) := hF₁.mono (inter_subset_right.trans hW_sub)
  have hFR_at2 : ContDiffAt ℝ 2 (fixedRestrict F ρ σ H) (μ₀, 0) :=
    ((contDiffOn_fixedRestrict hU'_open hEq' hF').contDiffAt ((hU'_open.preimage
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (fixedSubspace ρ H).subtypeL).continuous).mem_nhds
      (by simpa using hmU'))).of_le le_rfl
  have hd_FR := hasDerivAt_spatialFDeriv (𝕜 := ℝ) (by simpa using hFR_at2)
  have hd_F := hasDerivAt_spatialFDeriv (𝕜 := ℝ) (by simpa using hF)
  have hd_val_FR := (((fixedSubspace σ H).subtypeL.comp
    (ContinuousLinearMap.apply ℝ (fixedSubspace σ H) v)).hasFDerivAt).comp_hasDerivAt μ₀ hd_FR
  have hd_val_F := (ContinuousLinearMap.apply ℝ Y (v : E)).hasFDerivAt.comp_hasDerivAt μ₀ hd_F
  have hev : (fun μ ↦ (spatialFDeriv (𝕜 := ℝ) (fixedRestrict F ρ σ H) 0 μ v : Y)) =ᶠ[𝓝 μ₀]
      fun μ ↦ spatialFDeriv (𝕜 := ℝ) F 0 μ (v : E) := by
    filter_upwards [(hU'_open.preimage
      (continuous_id.prodMk continuous_const)).mem_nhds hmU'] with μ hμ
    exact spatialFDeriv_fixedRestrict hU'_open hμ hEq'
      ((hF'.contDiffAt (hU'_open.mem_nhds hμ)).differentiableAt (by norm_num)) v
  simpa [hd_FR.deriv, hd_F.deriv] using
    (hd_val_FR.congr_of_eventuallyEq hev.symm).unique hd_val_F

end SmoothnessAndDerivatives

/-! ### 3. Reynolds Averaging and Equivariant Branching Lemmas -/

section ReynoldsAveraging
variable {G E Y : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Equivariance of the spatial linearization $D_x F(\mu, 0)$ under `IsEquivariantOn F U ρ σ H`
at any interior trivial-branch point $(\mu, 0) \in U$. -/
theorem spatialFDeriv_comm_of_isEquivariantOn {F : ℝ × E → Y} {U : Set (ℝ × E)}
    {ρ : G →* (E ≃L[ℝ] E)} {σ : G →* (Y ≃L[ℝ] Y)} {H : Subgroup G}
    (hU : IsOpen U) {μ : ℝ} (hmem : (μ, (0 : E)) ∈ U) (hEq : IsEquivariantOn F U ρ σ H)
    (hF : DifferentiableAt ℝ F (μ, 0)) {g : G} (hg : g ∈ H) (v : E) :
    spatialFDeriv (𝕜 := ℝ) F 0 μ (ρ g v) = σ g (spatialFDeriv (𝕜 := ℝ) F 0 μ v) := by
  have hslice : HasFDerivAt (fun y : E ↦ F (μ, y)) (spatialFDeriv (𝕜 := ℝ) F 0 μ) (ρ g 0) := by
    simpa only [map_zero] using hasFDerivAt_timeSlice hF
  have h1 := hslice.comp 0 (ρ g : E →L[ℝ] E).hasFDerivAt
  have h2 := (σ g : Y →L[ℝ] Y).hasFDerivAt.comp 0 (hasFDerivAt_timeSlice hF)
  have hev : (fun x : E ↦ F (μ, ρ g x)) =ᶠ[𝓝 (0 : E)] fun x ↦ σ g (F (μ, x)) := by
    filter_upwards [(hU.preimage (continuous_const.prodMk continuous_id)).mem_nhds hmem,
      (hU.preimage (continuous_const.prodMk (ρ g).continuous)).mem_nhds
        (by simpa using hmem)] with x hx₁ hx₂
    exact hEq g hg μ x hx₁ hx₂
  simpa using DFunLike.congr_fun ((h1.congr_of_eventuallyEq hev.symm).unique h2) v

/-- **Reynolds averaging projection** $P_\Sigma x = |\Sigma|^{-1} \sum_{g \in \Sigma} \rho(g) x$
for a finite subgroup $\Sigma \le G$. -/
noncomputable def reynoldsProj (ρ : G →* (E ≃L[ℝ] E)) (H : Subgroup G) [Finite H] :
    E →L[ℝ] E := by
  let _ : Fintype H := Fintype.ofFinite H
  exact ((Nat.card H : ℝ)⁻¹) • ∑ g : H, (ρ g.1 : E →L[ℝ] E)

/-- Explicit finite-sum formula for `Bifurcation.reynoldsProj`. -/
theorem reynoldsProj_def (ρ : G →* (E ≃L[ℝ] E)) (H : Subgroup G) [Fintype H] :
    reynoldsProj ρ H = ((Fintype.card H : ℝ)⁻¹) • ∑ g : H, (ρ g.1 : E →L[ℝ] E) := by
  classical
  simp only [reynoldsProj, Nat.card_eq_fintype_card]; convert rfl

/-- Pointwise evaluation of `Bifurcation.reynoldsProj`. -/
theorem reynoldsProj_apply (ρ : G →* (E ≃L[ℝ] E)) (H : Subgroup G) [Fintype H] (x : E) :
    reynoldsProj ρ H x = ((Fintype.card H : ℝ)⁻¹) • ∑ g : H, ρ g.1 x := by
  rw [reynoldsProj_def]; simp

/-- The image of `reynoldsProj ρ H` lies in `fixedSubspace ρ H`. -/
theorem reynoldsProj_mem_fixedSubspace (ρ : G →* (E ≃L[ℝ] E)) (H : Subgroup G) [Finite H]
    (x : E) : reynoldsProj ρ H x ∈ fixedSubspace ρ H := by
  let _ : Fintype H := Fintype.ofFinite H
  intro h hh; rw [reynoldsProj_apply, map_smul, map_sum]; congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft (⟨h, hh⟩ : H)) _ _ fun g ↦ ?_
  change ρ h (ρ g.1 x) = ρ (h * g.1) x; rw [map_mul]; rfl

/-- `reynoldsProj ρ H` acts as the identity on `fixedSubspace ρ H`. -/
theorem reynoldsProj_apply_of_mem_fixedSubspace (ρ : G →* (E ≃L[ℝ] E)) (H : Subgroup G) [Finite H]
    {x : E} (hx : x ∈ fixedSubspace ρ H) : reynoldsProj ρ H x = x := by
  let _ : Fintype H := Fintype.ofFinite H
  rw [reynoldsProj_apply, Finset.sum_congr rfl fun g _ ↦ hx g.1 g.2, Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul]

/-- Under `IsEquivariantOn F U ρ ρ H`, the spatial linearization $D_x F(\mu, 0)$ commutes with
the Reynolds projection `reynoldsProj ρ H`. -/
theorem reynoldsProj_comm_of_isEquivariantOn {F : ℝ × E → E} {U : Set (ℝ × E)}
    {ρ : G →* (E ≃L[ℝ] E)} {H : Subgroup G} [Finite H]
    (hU : IsOpen U) {μ : ℝ} (hmem : (μ, (0 : E)) ∈ U) (hEq : IsEquivariantOn F U ρ ρ H)
    (hF : DifferentiableAt ℝ F (μ, 0)) (x : E) :
    reynoldsProj ρ H (spatialFDeriv (𝕜 := ℝ) F 0 μ x) =
      spatialFDeriv (𝕜 := ℝ) F 0 μ (reynoldsProj ρ H x) := by
  let _ : Fintype H := Fintype.ofFinite H
  rw [reynoldsProj_apply, reynoldsProj_apply, map_smul, map_sum]; congr 1
  exact Finset.sum_congr rfl fun g _ ↦
    (spatialFDeriv_comm_of_isEquivariantOn hU hmem hEq hF g.2 x).symm

/-- **Reynolds range characterization**: for a finite subgroup $\Sigma \le G$, the image of the
restricted linearization $D_x(F|_{E^\Sigma})(\mu, 0)$ in $E$ equals
$\mathrm{ran}\, D_x F(\mu, 0) \cap E^\Sigma$. -/
theorem map_range_spatialFDeriv_fixedRestrict {F : ℝ × E → E} {U : Set (ℝ × E)}
    {ρ : G →* (E ≃L[ℝ] E)} {H : Subgroup G} [Finite H]
    (hU : IsOpen U) {μ : ℝ} (hmem : (μ, (0 : E)) ∈ U) (hEq : IsEquivariantOn F U ρ ρ H)
    (hF : DifferentiableAt ℝ F (μ, 0)) :
    ((spatialFDeriv (𝕜 := ℝ) (fixedRestrict F ρ ρ H) 0 μ).range).map
        (fixedSubspace ρ H).subtype =
      (spatialFDeriv (𝕜 := ℝ) F 0 μ).range ⊓ fixedSubspace ρ H := by
  ext y
  simp only [Submodule.mem_map, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
    Submodule.coe_subtype, Submodule.mem_inf]
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨⟨w.1, (spatialFDeriv_fixedRestrict hU hmem hEq hF w).symm⟩, Subtype.coe_prop _⟩
  · rintro ⟨⟨x, rfl⟩, hy⟩
    let w : fixedSubspace ρ H := ⟨reynoldsProj ρ H x, reynoldsProj_mem_fixedSubspace ρ H x⟩
    refine ⟨spatialFDeriv (𝕜 := ℝ) (fixedRestrict F ρ ρ H) 0 μ w, ⟨w, rfl⟩, ?_⟩
    rw [spatialFDeriv_fixedRestrict hU hmem hEq hF w]
    change spatialFDeriv (𝕜 := ℝ) F 0 μ (reynoldsProj ρ H x) = spatialFDeriv (𝕜 := ℝ) F 0 μ x
    rw [← reynoldsProj_comm_of_isEquivariantOn hU hmem hEq hF x,
      reynoldsProj_apply_of_mem_fixedSubspace ρ H hy]

end ReynoldsAveraging

section EquivariantBranchingTheorems
variable {G E Y : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **General Banach-space Equivariant Branching Lemma**: if the fixed-point restriction
`fixedRestrict F ρ σ H` satisfies `IsCrandallRabinowitzAt` at $(\mu_0, v_0)$ with $v_0 \in
E^\Sigma$, then $F$ admits a $C^k$ bifurcating solution branch $(\mu(s), x(s))$ lying in
$E^\Sigma$, tangent to $v_0$ at $s = 0$, and nontrivial for $s \neq 0$. -/
theorem exists_equivariant_branching_of_isCrandallRabinowitzAt
    {F : ℝ × E → Y} {U : Set (ℝ × E)} {ρ : G →* (E ≃L[ℝ] E)} {σ : G →* (Y ≃L[ℝ] Y)}
    {H : Subgroup G} {μ₀ : ℝ} {v₀ : fixedSubspace ρ H} {k : ℕ∞}
    (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U) (hk : 1 ≤ k)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (hEq : IsEquivariantOn F U ρ σ H)
    (hCR : IsCrandallRabinowitzAt (fixedRestrict F ρ σ H) μ₀ v₀) :
    ∃ (ε : ℝ) (μ : ℝ → ℝ) (x : ℝ → fixedSubspace ρ H),
      0 < ε ∧ μ 0 = μ₀ ∧ x 0 = 0 ∧
      ContDiffOn ℝ k μ (Ioo (-ε) ε) ∧ ContDiffOn ℝ k x (Ioo (-ε) ε) ∧
      HasDerivAt (fun s ↦ (x s : E)) (v₀ : E) 0 ∧
      (∀ s ∈ Ioo (-ε) ε, s ≠ 0 → x s ≠ 0) ∧
      (∀ s ∈ Ioo (-ε) ε, (μ s, (x s : E)) ∈ U ∧ F (μ s, (x s : E)) = 0) := by
  let emb := (ContinuousLinearMap.id ℝ ℝ).prodMap (fixedSubspace ρ H).subtypeL
  have hV : IsOpen (emb ⁻¹' U) := hU.preimage emb.continuous
  have h0V : (μ₀, (0 : fixedSubspace ρ H)) ∈ emb ⁻¹' U := by simpa [emb] using hmem
  have hFR_cd := contDiffOn_fixedRestrict hU hEq hF
  obtain ⟨Z, hZ_cl, hZ_compl⟩ := exists_isClosed_isCompl_span_singleton hCR.ne_zero
  let μ := crandallRabinowitzParam hV h0V hk hFR_cd hCR hZ_cl hZ_compl
  let x := crandallRabinowitzState hV h0V hk hFR_cd hCR hZ_cl hZ_compl
  obtain ⟨ε, hε, W, -, -, hWV, hμ_cd, -, -, hx_cd, hx_hd, -, hx_ne, hbr, -⟩ :=
    exists_crandallRabinowitz_open_nhds hV h0V hk hFR_cd hCR hZ_cl hZ_compl
  refine ⟨ε, μ, x, hε, crandallRabinowitzParam_zero hV h0V hk hFR_cd hCR hZ_cl hZ_compl,
    crandallRabinowitzState_zero hV h0V hk hFR_cd hCR hZ_cl hZ_compl, hμ_cd, hx_cd, ?_, hx_ne, ?_⟩
  · simpa [Function.comp_def] using
      (fixedSubspace ρ H).subtypeL.hasFDerivAt.comp_hasDerivAt 0 hx_hd
  · intro s hs; obtain ⟨hsW, hFR0⟩ := hbr s hs; have hsU : (μ s, (x s : E)) ∈ U := hWV hsW
    refine ⟨hsU, ?_⟩
    rw [← fixedRestrict_apply_of_mem hEq (q := (μ s, x s)) hsU, hFR0, Submodule.coe_zero]

end EquivariantBranchingTheorems

section FiniteDimensionalEquivariantBranching
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Under the hypotheses of the finite-dimensional Equivariant Branching Lemma, the restricted
map `fixedRestrict F ρ ρ H` satisfies `IsCrandallRabinowitzAt` at $(\mu_0, v_0)$. -/
theorem isCrandallRabinowitzAt_fixedRestrict
    {F : ℝ × E → E} {U : Set (ℝ × E)} {ρ : G →* (E ≃L[ℝ] E)} {H : Subgroup G} [Finite H]
    {μ₀ : ℝ} {v₀ : E} {k : ℕ∞}
    (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U) (hk : 1 ≤ k)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (htriv : ∀ᶠ μ in 𝓝 μ₀, F (μ, 0) = 0)
    (hEq : IsEquivariantOn F U ρ ρ H)
    (hker : (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).ker ⊓ fixedSubspace ρ H = Submodule.span ℝ {v₀})
    (hv₀ : v₀ ≠ 0)
    (htrans : (_root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) μ₀) v₀ ∉
      (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range) :
    have hv₀_mem : v₀ ∈ fixedSubspace ρ H :=
      (hker.symm ▸ Submodule.mem_span_singleton_self v₀).2
    IsCrandallRabinowitzAt (fixedRestrict F ρ ρ H) μ₀ ⟨v₀, hv₀_mem⟩ := by
  let V := fixedSubspace ρ H
  let v₀' : V := ⟨v₀, (hker.symm ▸ Submodule.mem_span_singleton_self v₀).2⟩
  let emb := (ContinuousLinearMap.id ℝ ℝ).prodMap V.subtypeL
  have hk2 : (2 : ℕ∞) ≤ k + 1 := by simpa [one_add_one_eq_two] using add_le_add_left hk 1
  have hFR_at2 : ContDiffAt ℝ 2 (fixedRestrict F ρ ρ H) (μ₀, 0) :=
    (((contDiffOn_fixedRestrict hU hEq hF).of_le (WithTop.coe_le_coe.mpr hk2)).contDiffAt
      ((hU.preimage emb.continuous).mem_nhds (by simpa [emb] using hmem)))
  have hF_at2 : ContDiffAt ℝ 2 F (μ₀, 0) :=
    (hF.of_le (WithTop.coe_le_coe.mpr hk2)).contDiffAt (hU.mem_nhds hmem)
  have hF_diff : DifferentiableAt ℝ F (μ₀, 0) := hF_at2.differentiableAt (by norm_num)
  have hv₀'_ne : v₀' ≠ 0 := fun h0 ↦ hv₀ (congrArg Subtype.val h0)
  let L₀_V := spatialFDeriv (𝕜 := ℝ) (fixedRestrict F ρ ρ H) 0 μ₀
  have hker_V : L₀_V.ker = Submodule.span ℝ {v₀'} := by
    ext w
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_span_singleton]
    constructor
    · intro hw
      have hwE : spatialFDeriv (𝕜 := ℝ) F 0 μ₀ (w : E) = 0 := by
        rw [← spatialFDeriv_fixedRestrict hU hmem hEq hF_diff w, hw, Submodule.coe_zero]
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
        (show (w : E) ∈ Submodule.span ℝ {v₀} from hker ▸ ⟨hwE, w.2⟩)
      exact ⟨c, Subtype.ext hc⟩
    · rintro ⟨c, rfl⟩; apply Subtype.ext
      rw [spatialFDeriv_fixedRestrict hU hmem hEq hF_diff, Submodule.coe_zero]
      exact (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).ker.smul_mem c
        (hker.symm ▸ Submodule.mem_span_singleton_self v₀).1
  have hrank_coker : Module.rank ℝ (V ⧸ L₀_V.range) = 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (L₀_V : V →ₗ[ℝ] V)
    have h2 := Submodule.finrank_quotient_add_finrank L₀_V.range
    change Module.finrank ℝ L₀_V.range + Module.finrank ℝ L₀_V.ker = Module.finrank ℝ V at h1
    change Module.finrank ℝ (V ⧸ L₀_V.range) + Module.finrank ℝ L₀_V.range =
      Module.finrank ℝ V at h2
    rw [hker_V, finrank_span_singleton hv₀'_ne] at h1
    change Module.rank ℝ (V ⧸ L₀_V.range) = 1
    rw [← Module.finrank_eq_rank ℝ (V ⧸ L₀_V.range),
      show Module.finrank ℝ (V ⧸ L₀_V.range) = 1 from by omega, Nat.cast_one]
  have htrans_V : (_root_.deriv (spatialFDeriv (𝕜 := ℝ) (fixedRestrict F ρ ρ H) 0) μ₀) v₀' ∉
      L₀_V.range := fun hmem_rng ↦ by
    have hmem_map := Submodule.mem_map_of_mem (f := V.subtype) hmem_rng
    rw [Submodule.coe_subtype, deriv_spatialFDeriv_fixedRestrict hU hmem hEq hF_at2 v₀',
      map_range_spatialFDeriv_fixedRestrict hU hmem hEq hF_diff] at hmem_map
    exact htrans hmem_map.1
  exact ⟨hFR_at2, htriv.mono fun μ hμ ↦ fixedRestrict_apply_zero_of_eq_zero hμ, hv₀'_ne, hker_V,
    L₀_V.range.isClosed_of_finiteDimensional, hrank_coker, htrans_V⟩

/-- **Finite-Dimensional Equivariant Branching Lemma** (Golubitsky–Stewart–Schaeffer): for
finite-dimensional $E / \mathbb{R}$, finite $\Sigma \le G$, $F \in C^{k+1}(U, E)$ ($1 \le k$)
$\Sigma$-equivariant near $(\mu_0, 0) \in U$ with $F(\mu, 0) = 0$ near $\mu_0$, $\ker D_x
F(\mu_0, 0) \cap E^\Sigma = \mathbb{R} v_0$ ($v_0 \ne 0$), and $(\partial_\mu D_x F(\mu_0, 0))
v_0 \notin \mathrm{ran}\, D_x F(\mu_0, 0)$, there exists a $C^k$ branch tangent to $v_0$ at
$s = 0$ in $\mathbb{R} \times E^\Sigma$ with $x(s) \ne 0$ for $s \ne 0$. -/
theorem exists_equivariant_branching
    {F : ℝ × E → E} {U : Set (ℝ × E)} {ρ : G →* (E ≃L[ℝ] E)} {H : Subgroup G} [Finite H]
    {μ₀ : ℝ} {v₀ : E} {k : ℕ∞}
    (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U) (hk : 1 ≤ k)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (htriv : ∀ᶠ μ in 𝓝 μ₀, F (μ, 0) = 0)
    (hEq : IsEquivariantOn F U ρ ρ H)
    (hker : (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).ker ⊓ fixedSubspace ρ H = Submodule.span ℝ {v₀})
    (hv₀ : v₀ ≠ 0)
    (htrans : (_root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) μ₀) v₀ ∉
      (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range) :
    ∃ (ε : ℝ) (μ : ℝ → ℝ) (x : ℝ → fixedSubspace ρ H),
      0 < ε ∧ μ 0 = μ₀ ∧ x 0 = 0 ∧
      ContDiffOn ℝ k μ (Ioo (-ε) ε) ∧ ContDiffOn ℝ k x (Ioo (-ε) ε) ∧
      HasDerivAt (fun s ↦ (x s : E)) v₀ 0 ∧
      (∀ s ∈ Ioo (-ε) ε, s ≠ 0 → x s ≠ 0) ∧
      (∀ s ∈ Ioo (-ε) ε, (μ s, (x s : E)) ∈ U ∧ F (μ s, (x s : E)) = 0) :=
  exists_equivariant_branching_of_isCrandallRabinowitzAt hU hmem hk hF hEq
    (isCrandallRabinowitzAt_fixedRestrict hU hmem hk hF htriv hEq hker hv₀ htrans)

end FiniteDimensionalEquivariantBranching

/-! ### 4. Symmetric-Group Axial Subgroups on the Zero-Sum Hyperplane $\mathbf{1}_{V_o}^\perp$ -/

section SymmetricZeroSumAxial

/-- The **zero-sum hyperplane** $\mathbf{1}_{V_o}^\perp = \{w \in \ell^2(V_o) \mid
\sum_{j \in V_o} w_j = 0\}$ inside `EuclideanSpace ℝ V_o`. -/
def zeroSumSubspace (V_o : Type*) [Fintype V_o] : Submodule ℝ (EuclideanSpace ℝ V_o) where
  carrier := {w : EuclideanSpace ℝ V_o | ∑ j : V_o, w j = 0}
  add_mem' hw₁ hw₂ := by
    simp only [Set.mem_ofPred_eq] at hw₁ hw₂ ⊢; simp [Finset.sum_add_distrib, hw₁, hw₂]
  zero_mem' := by simp
  smul_mem' c w hw := by simp only [Set.mem_ofPred_eq] at hw ⊢; simp [← Finset.mul_sum, hw]

/-- Carrier characterization of `Bifurcation.zeroSumSubspace`. -/
theorem zeroSumSubspace_def (V_o : Type*) [Fintype V_o] :
    (zeroSumSubspace V_o : Set (EuclideanSpace ℝ V_o)) =
      {w : EuclideanSpace ℝ V_o | ∑ j : V_o, w j = 0} := by rfl

/-- Membership characterization for `Bifurcation.zeroSumSubspace`. -/
@[simp, grind =] theorem mem_zeroSumSubspace_iff {V_o : Type*} [Fintype V_o]
    {w : EuclideanSpace ℝ V_o} : w ∈ zeroSumSubspace V_o ↔ ∑ j : V_o, w j = 0 := by rfl

/-- The zero-sum hyperplane `zeroSumSubspace V_o` is closed in `EuclideanSpace ℝ V_o`. -/
theorem isClosed_zeroSumSubspace (V_o : Type*) [Fintype V_o] :
    IsClosed (zeroSumSubspace V_o : Set (EuclideanSpace ℝ V_o)) := by
  let S : EuclideanSpace ℝ V_o →L[ℝ] ℝ := ∑ j : V_o, EuclideanSpace.proj (𝕜 := ℝ) j
  rw [show (zeroSumSubspace V_o : Set (EuclideanSpace ℝ V_o)) = (S.ker : Set _) by
    ext w; simp [S]]
  exact S.isClosed_ker

/-- The canonical left permutation representation of $\mathrm{Sym}(V_o)$ on
`EuclideanSpace ℝ V_o`, acting by $(\rho(\sigma) w)_j = w_{\sigma^{-1}(j)}$. -/
noncomputable def permEuclideanRep (V_o : Type*) [Fintype V_o] :
    Equiv.Perm V_o →* (EuclideanSpace ℝ V_o ≃L[ℝ] EuclideanSpace ℝ V_o) where
  toFun σ := (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).toContinuousLinearEquiv
  map_one' := by ext w j; rfl
  map_mul' σ τ := by ext w j; rfl

/-- Definitional unfolding of `Bifurcation.permEuclideanRep`. -/
theorem permEuclideanRep_def (V_o : Type*) [Fintype V_o] (σ : Equiv.Perm V_o) :
    permEuclideanRep V_o σ =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).toContinuousLinearEquiv := by rfl

/-- Coordinatewise evaluation of `permEuclideanRep`: $(\rho(\sigma) w)_j = w_{\sigma^{-1}(j)}$. -/
@[simp, grind =] theorem permEuclideanRep_apply {V_o : Type*} [Fintype V_o]
    (σ : Equiv.Perm V_o) (w : EuclideanSpace ℝ V_o) (j : V_o) :
    permEuclideanRep V_o σ w j = w (σ⁻¹ j) := by rfl

/-- `permEuclideanRep` acts by linear isometries on `EuclideanSpace ℝ V_o`. -/
@[simp] theorem norm_permEuclideanRep (V_o : Type*) [Fintype V_o] (σ : Equiv.Perm V_o)
    (w : EuclideanSpace ℝ V_o) : ‖permEuclideanRep V_o σ w‖ = ‖w‖ :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).norm_map w

private lemma permEuclideanRep_mem_zeroSumSubspace {V_o : Type*} [Fintype V_o]
    (σ : Equiv.Perm V_o) {w : EuclideanSpace ℝ V_o} (hw : w ∈ zeroSumSubspace V_o) :
    permEuclideanRep V_o σ w ∈ zeroSumSubspace V_o := by
  rw [mem_zeroSumSubspace_iff] at hw ⊢
  calc ∑ j : V_o, permEuclideanRep V_o σ w j = ∑ j : V_o, w (σ⁻¹ j) := by simp
    _ = ∑ j : V_o, w j := Fintype.sum_equiv σ.symm _ _ fun _ ↦ rfl
    _ = 0 := hw

/-- Restriction of the permutation representation `permEuclideanRep V_o` to the invariant
zero-sum hyperplane `zeroSumSubspace V_o`. -/
noncomputable def permZeroSumRep (V_o : Type*) [Fintype V_o] :
    Equiv.Perm V_o →* (zeroSumSubspace V_o ≃L[ℝ] zeroSumSubspace V_o) where
  toFun σ :=
    { toFun := fun w ↦ ⟨permEuclideanRep V_o σ w.1, permEuclideanRep_mem_zeroSumSubspace σ w.2⟩
      invFun := fun w ↦
        ⟨permEuclideanRep V_o σ⁻¹ w.1, permEuclideanRep_mem_zeroSumSubspace σ⁻¹ w.2⟩
      left_inv := fun w ↦ Subtype.ext <| by ext j; change w.1 (σ⁻¹ (σ j)) = w.1 j; simp
      right_inv := fun w ↦ Subtype.ext <| by ext j; change w.1 (σ (σ⁻¹ j)) = w.1 j; simp
      map_add' := fun u v ↦ Subtype.ext (map_add (permEuclideanRep V_o σ) u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (map_smul (permEuclideanRep V_o σ) c u.1)
      continuous_toFun :=
        ((permEuclideanRep V_o σ).continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        ((permEuclideanRep V_o σ⁻¹).continuous.comp continuous_subtype_val).subtype_mk _ }
  map_one' := by ext w j; change permEuclideanRep V_o 1 w.1 j = w.1 j; rw [map_one]; rfl
  map_mul' σ τ := by
    ext w j; change permEuclideanRep V_o (σ * τ) w.1 j =
      permEuclideanRep V_o σ (permEuclideanRep V_o τ w.1) j; rw [map_mul]; rfl

/-- Definitional unfolding of `Bifurcation.permZeroSumRep` via `permEuclideanRep`. -/
theorem permZeroSumRep_def (V_o : Type*) [Fintype V_o] (σ : Equiv.Perm V_o)
    (w : zeroSumSubspace V_o) :
    (permZeroSumRep V_o σ w : EuclideanSpace ℝ V_o) =
      permEuclideanRep V_o σ (w : EuclideanSpace ℝ V_o) := by rfl

/-- Coercion of `permZeroSumRep` to `EuclideanSpace ℝ V_o` agrees with `permEuclideanRep`. -/
@[simp, grind =] theorem coe_permZeroSumRep_apply {V_o : Type*} [Fintype V_o]
    (σ : Equiv.Perm V_o) (w : zeroSumSubspace V_o) :
    (permZeroSumRep V_o σ w : EuclideanSpace ℝ V_o) =
      permEuclideanRep V_o σ (w : EuclideanSpace ℝ V_o) := by rfl

/-- `permZeroSumRep` acts by linear isometries on `zeroSumSubspace V_o`. -/
theorem norm_permZeroSumRep (V_o : Type*) [Fintype V_o] (σ : Equiv.Perm V_o)
    (w : zeroSumSubspace V_o) : ‖permZeroSumRep V_o σ w‖ = ‖w‖ :=
  norm_permEuclideanRep V_o σ (w : EuclideanSpace ℝ V_o)

/-- The **setwise stabilizer** $\mathrm{Stab}(A) = \{\sigma \in \mathrm{Sym}(V_o) \mid
\forall j,\, \sigma(j) \in A \iff j \in A\}$ of a subset $A \subseteq V_o$. -/
def setStabilizer {V_o : Type*} (A : Finset V_o) : Subgroup (Equiv.Perm V_o) where
  carrier := {σ : Equiv.Perm V_o | ∀ j, σ j ∈ A ↔ j ∈ A}
  mul_mem' {_ τ} hσ hτ j := (hσ (τ j)).trans (hτ j)
  one_mem' _ := Iff.rfl
  inv_mem' {σ} hσ j := by simpa using (hσ (σ⁻¹ j)).symm

/-- Carrier characterization of `Bifurcation.setStabilizer`. -/
theorem setStabilizer_def {V_o : Type*} (A : Finset V_o) :
    (setStabilizer A : Set (Equiv.Perm V_o)) =
      {σ : Equiv.Perm V_o | ∀ j, σ j ∈ A ↔ j ∈ A} := by rfl

/-- Membership characterization for `Bifurcation.setStabilizer`. -/
@[simp, grind =] theorem mem_setStabilizer_iff {V_o : Type*} {A : Finset V_o}
    {σ : Equiv.Perm V_o} : σ ∈ setStabilizer A ↔ ∀ j, σ j ∈ A ↔ j ∈ A := by rfl

/-- The **axial vector** associated to a subset $A \subseteq V_o$ in `zeroSumSubspace V_o`, with
coordinate $|A^c|$ on $j \in A$ and $-|A|$ on $j \notin A$. -/
noncomputable def axialVec {V_o : Type*} [Fintype V_o] [DecidableEq V_o] (A : Finset V_o) :
    zeroSumSubspace V_o :=
  ⟨(EuclideanSpace.equiv V_o ℝ).symm fun j ↦ if j ∈ A then (Aᶜ.card : ℝ) else -(A.card : ℝ), by
    rw [mem_zeroSumSubspace_iff]
    change ∑ j : V_o, (if j ∈ A then (Aᶜ.card : ℝ) else -(A.card : ℝ)) = 0
    rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
      show Finset.univ.filter (· ∉ A) = Aᶜ from by ext x; simp,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring⟩

/-- Definitional unfolding of `Bifurcation.axialVec` in `EuclideanSpace ℝ V_o`. -/
theorem axialVec_def {V_o : Type*} [Fintype V_o] [DecidableEq V_o] (A : Finset V_o) :
    (axialVec A : EuclideanSpace ℝ V_o) =
      (EuclideanSpace.equiv V_o ℝ).symm fun j ↦ if j ∈ A then (Aᶜ.card : ℝ) else -(A.card : ℝ) :=
  by rfl

/-- Coordinatewise evaluation of `Bifurcation.axialVec`. -/
@[simp, grind =] theorem coe_axialVec_apply {V_o : Type*} [Fintype V_o] [DecidableEq V_o]
    (A : Finset V_o) (j : V_o) :
    (axialVec A : EuclideanSpace ℝ V_o) j =
      if j ∈ A then (Aᶜ.card : ℝ) else -(A.card : ℝ) := by rfl

/-- When both $A$ and $A^c$ are nonempty, `axialVec A` is nonzero in `zeroSumSubspace V_o`. -/
theorem axialVec_ne_zero {V_o : Type*} [Fintype V_o] [DecidableEq V_o] {A : Finset V_o}
    (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) : axialVec A ≠ 0 := by
  intro h0; obtain ⟨j, hj⟩ := hA
  have hval := congrArg (fun w : zeroSumSubspace V_o ↦ (w : EuclideanSpace ℝ V_o) j) h0
  simp only [coe_axialVec_apply, hj, ↓reduceIte, ZeroMemClass.coe_zero, PiLp.zero_apply] at hval
  linarith [show (0 : ℝ) < (Aᶜ.card : ℝ) from Nat.cast_pos.mpr (Finset.card_pos.mpr hAc)]

private lemma swap_mem_setStabilizer {V_o : Type*} [DecidableEq V_o] {A : Finset V_o}
    {j₁ j₂ : V_o} (h : j₁ ∈ A ↔ j₂ ∈ A) : Equiv.swap j₁ j₂ ∈ setStabilizer A := by
  intro k; by_cases hk₁ : k = j₁
  · subst hk₁; simpa using h.symm
  · by_cases hk₂ : k = j₂
    · subst hk₂; simpa using h
    · simp [Equiv.swap_apply_of_ne_of_ne hk₁ hk₂]

private lemma eq_zero_of_const_zeroSum {V_o : Type*} [Fintype V_o] (w : zeroSumSubspace V_o)
    (j₀ : V_o) (hc : ∀ j : V_o, (w : EuclideanSpace ℝ V_o) j = (w : EuclideanSpace ℝ V_o) j₀) :
    w = 0 := by
  have h0 : ∑ x : V_o, (w : EuclideanSpace ℝ V_o) x = 0 := w.2
  have hsum : (Fintype.card V_o : ℝ) * (w : EuclideanSpace ℝ V_o) j₀ = 0 := by
    simpa [Finset.sum_congr rfl fun j _ ↦ hc j, nsmul_eq_mul] using h0
  have : Nonempty V_o := ⟨j₀⟩
  have hj₀ := (mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  exact Subtype.ext (by ext j; rw [hc j, hj₀]; rfl)

/-- **Axiality theorem for $S_{V_o}$ set stabilizers**: the fixed-point subspace of
$\mathrm{Stab}(A)$ inside $\mathbf{1}_{V_o}^\perp$ equals $\mathbb{R} \cdot \mathrm{axialVec}(A)$
for every subset $A \subseteq V_o$. -/
theorem fixedSubspace_setStabilizer_eq_span_axialVec (V_o : Type*) [Fintype V_o] [DecidableEq V_o]
    (A : Finset V_o) :
    fixedSubspace (permZeroSumRep V_o) (setStabilizer A) = Submodule.span ℝ {axialVec A} := by
  apply le_antisymm
  · intro w hw; rw [mem_fixedSubspace_iff] at hw
    have hswap : ∀ {j₁ j₂ : V_o}, (j₁ ∈ A ↔ j₂ ∈ A) →
        (w : EuclideanSpace ℝ V_o) j₁ = (w : EuclideanSpace ℝ V_o) j₂ := fun {j₁ j₂} h ↦ by
      simpa using (congrArg (fun u : zeroSumSubspace V_o ↦ (u : EuclideanSpace ℝ V_o) j₁)
        (hw (Equiv.swap j₁ j₂) (swap_mem_setStabilizer h))).symm
    by_cases hboth : A.Nonempty ∧ Aᶜ.Nonempty
    · obtain ⟨⟨j₀, hj₀⟩, ⟨k₀, hk₀⟩⟩ := hboth
      have hconst_A : ∀ j ∈ A, (w : EuclideanSpace ℝ V_o) j = (w : EuclideanSpace ℝ V_o) j₀ :=
        fun j hj ↦ hswap (iff_of_true hj hj₀)
      have hconst_Ac : ∀ k ∈ Aᶜ,
          (w : EuclideanSpace ℝ V_o) k = (w : EuclideanSpace ℝ V_o) k₀ := fun k hk ↦
        hswap (iff_of_false (Finset.mem_compl.mp hk) (Finset.mem_compl.mp hk₀))
      have hsplit : (A.card : ℝ) * (w : EuclideanSpace ℝ V_o) j₀ +
          (Aᶜ.card : ℝ) * (w : EuclideanSpace ℝ V_o) k₀ = 0 := by
        have h0 : ∑ x : V_o, (w : EuclideanSpace ℝ V_o) x = 0 := w.2
        rw [← Finset.sum_add_sum_compl A, Finset.sum_congr rfl hconst_A,
          Finset.sum_congr rfl hconst_Ac] at h0
        simpa [nsmul_eq_mul] using h0
      have hc_ne : (Aᶜ.card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.card_pos.mpr ⟨k₀, hk₀⟩))
      rw [Submodule.mem_span_singleton]
      refine ⟨(w : EuclideanSpace ℝ V_o) j₀ / (Aᶜ.card : ℝ), Subtype.ext ?_⟩
      ext x; simp only [SetLike.val_smul, PiLp.smul_apply, smul_eq_mul, coe_axialVec_apply]
      by_cases hx : x ∈ A
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim, hconst_A x hx, div_mul_cancel₀ _ hc_ne]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim, hconst_Ac x (Finset.mem_compl.mpr hx)]
        field_simp [hc_ne]; linarith
    · suffices w = 0 by rw [this]; exact Submodule.zero_mem _
      rcases isEmpty_or_nonempty V_o with hEmpty | ⟨⟨j₀⟩⟩
      · exact Subtype.ext (by ext j; exact hEmpty.elim j)
      · refine eq_zero_of_const_zeroSum w j₀ fun j ↦ hswap ?_
        rcases not_and_or.mp hboth with hA | hAc
        · simp [Finset.not_nonempty_iff_eq_empty.mp hA]
        · have hAe := Finset.not_nonempty_iff_eq_empty.mp hAc
          rw [Finset.compl_eq_empty_iff] at hAe; simp [hAe]
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    intro σ hσ; apply Subtype.ext; ext j
    simp only [coe_permZeroSumRep_apply, permEuclideanRep_apply, coe_axialVec_apply]
    have hiff : σ⁻¹ j ∈ A ↔ j ∈ A := by simpa using (mem_setStabilizer_iff.mp hσ (σ⁻¹ j)).symm
    by_cases hj : j ∈ A
    · have hj' : σ.symm j ∈ A := hiff.mpr hj; simp [hj, hj']
    · have hj' : σ.symm j ∉ A := fun h ↦ hj (hiff.mp h); simp [hj, hj']

end SymmetricZeroSumAxial

/-! ### 5. Positive and Sharpness Symmetric Bifurcation Witnesses -/

section SymmetricWitnesses

private lemma isLittleO_cubic_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (fun w : E ↦ ‖w‖ ^ 2 • w) =o[𝓝 0] (fun w ↦ w) := by
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : E) (Real.sqrt_pos.mpr hε)] with w hw
  rw [mem_ball_zero_iff] at hw
  have hsq : ‖w‖ ^ 2 ≤ ε := by nlinarith [Real.sq_sqrt hε.le, norm_nonneg w]
  simpa [norm_smul, mul_assoc] using mul_le_mul_of_nonneg_right hsq (norm_nonneg w)

/-- Symmetric cubic pitchfork map $F(\mu, w) = (\mu - 1) w - \Vert w \Vert^2 w$ on
$\mathbb{R} \times \mathbf{1}_{V_o}^\perp$. -/
noncomputable def symmPitchfork (V_o : Type*) [Fintype V_o]
    (p : ℝ × zeroSumSubspace V_o) : zeroSumSubspace V_o :=
  (p.1 - 1) • p.2 - ‖p.2‖ ^ 2 • p.2

/-- Definitional unfolding of `Bifurcation.symmPitchfork`. -/
theorem symmPitchfork_def (V_o : Type*) [Fintype V_o] (p : ℝ × zeroSumSubspace V_o) :
    symmPitchfork V_o p = (p.1 - 1) • p.2 - ‖p.2‖ ^ 2 • p.2 := by rfl

/-- Pointwise evaluation of `Bifurcation.symmPitchfork`. -/
@[simp, grind =] theorem symmPitchfork_apply (V_o : Type*) [Fintype V_o] (μ : ℝ)
    (w : zeroSumSubspace V_o) : symmPitchfork V_o (μ, w) = (μ - 1) • w - ‖w‖ ^ 2 • w := by rfl

private lemma contDiff_symmPitchfork (V_o : Type*) [Fintype V_o] :
    ContDiff ℝ (⊤ : ℕ∞ω) (symmPitchfork V_o) :=
  ((contDiff_fst.sub contDiff_const).smul contDiff_snd).sub
    (((contDiff_norm_sq ℝ).comp contDiff_snd).smul contDiff_snd)

private lemma spatialFDeriv_symmPitchfork (V_o : Type*) [Fintype V_o] (μ : ℝ) :
    spatialFDeriv (𝕜 := ℝ) (symmPitchfork V_o) 0 μ =
      (μ - 1) • ContinuousLinearMap.id ℝ (zeroSumSubspace V_o) :=
  (hasFDerivAt_timeSlice ((contDiff_symmPitchfork V_o).differentiable (by simp) (μ, 0))).unique
    (hasFDerivAt_iff_isLittleO_nhds_zero.mpr <| by
      simpa [sub_eq_add_neg, add_assoc] using
        (isLittleO_cubic_zero (E := zeroSumSubspace V_o)).neg_left)

/-- **Positive symmetric-group witness**: for proper nonempty $A \subset V_o$, `symmPitchfork V_o`
admits a $C^\infty$ branch at $\mu_0 = 1$ in `fixedSubspace (permZeroSumRep V_o)` for
`setStabilizer A`, tangent to `axialVec A`. -/
theorem exists_equivariant_branching_symmPitchfork (V_o : Type*) [Fintype V_o] [DecidableEq V_o]
    {A : Finset V_o} (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) :
    ∃ (ε : ℝ) (μ : ℝ → ℝ)
      (x : ℝ → fixedSubspace (permZeroSumRep V_o) (setStabilizer A)),
      0 < ε ∧ μ 0 = 1 ∧ x 0 = 0 ∧
      ContDiffOn ℝ (⊤ : ℕ∞) μ (Ioo (-ε) ε) ∧ ContDiffOn ℝ (⊤ : ℕ∞) x (Ioo (-ε) ε) ∧
      HasDerivAt (fun s ↦ (x s : zeroSumSubspace V_o)) (axialVec A) 0 ∧
      (∀ s ∈ Ioo (-ε) ε, s ≠ 0 → x s ≠ 0) ∧
      (∀ s ∈ Ioo (-ε) ε, symmPitchfork V_o (μ s, (x s : zeroSumSubspace V_o)) = 0) := by
  have hsp1 : spatialFDeriv (𝕜 := ℝ) (symmPitchfork V_o) 0 1 = 0 := by
    rw [spatialFDeriv_symmPitchfork, sub_self, zero_smul]
  have hker : (spatialFDeriv (𝕜 := ℝ) (symmPitchfork V_o) 0 1).ker ⊓
      fixedSubspace (permZeroSumRep V_o) (setStabilizer A) = Submodule.span ℝ {axialVec A} := by
    rw [hsp1]; ext w; simp [fixedSubspace_setStabilizer_eq_span_axialVec V_o A]
  have hd_sp : _root_.deriv (spatialFDeriv (𝕜 := ℝ) (symmPitchfork V_o) 0) 1 =
      ContinuousLinearMap.id ℝ (zeroSumSubspace V_o) := by
    rw [funext (spatialFDeriv_symmPitchfork V_o)]
    simpa using (((hasDerivAt_id (1 : ℝ)).sub_const 1).smul_const
      (ContinuousLinearMap.id ℝ (zeroSumSubspace V_o))).deriv
  have htrans : (_root_.deriv (spatialFDeriv (𝕜 := ℝ) (symmPitchfork V_o) 0) 1) (axialVec A) ∉
      (spatialFDeriv (𝕜 := ℝ) (symmPitchfork V_o) 0 1).range := by
    rw [hd_sp, hsp1]; simp [axialVec_ne_zero hA hAc]
  obtain ⟨ε, μ, x, hε, hμ0, hx0, hμ_cd, hx_cd, hx_hd, hx_ne, hbr⟩ :=
    exists_equivariant_branching (k := ⊤) isOpen_univ (Set.mem_univ (1, 0)) (by simp)
      ((contDiff_symmPitchfork V_o).contDiffOn.of_le le_top)
      (Eventually.of_forall fun _ ↦ by simp)
      (fun g _ μ w _ _ ↦ by simp [symmPitchfork, map_sub, map_smul])
      hker (axialVec_ne_zero hA hAc) htrans
  exact ⟨ε, μ, x, hε, hμ0, hx0, hμ_cd, hx_cd, hx_hd, hx_ne, fun s hs ↦ (hbr s hs).2⟩

/-- **Concrete $S_2$ positive witness**: `symmPitchfork (Fin 2)` bifurcates at $\mu_0 = 1$ in
`fixedSubspace (permZeroSumRep (Fin 2)) (setStabilizer {0})` along `axialVec {0}` $= (1, -1)$. -/
theorem exists_equivariant_branching_symmPitchfork_fin2 :
    ∃ (ε : ℝ) (μ : ℝ → ℝ)
      (x : ℝ → fixedSubspace (permZeroSumRep (Fin 2)) (setStabilizer ({0} : Finset (Fin 2)))),
      0 < ε ∧ μ 0 = 1 ∧ x 0 = 0 ∧
      ContDiffOn ℝ (⊤ : ℕ∞) μ (Ioo (-ε) ε) ∧ ContDiffOn ℝ (⊤ : ℕ∞) x (Ioo (-ε) ε) ∧
      HasDerivAt (fun s ↦ (x s : zeroSumSubspace (Fin 2))) (axialVec ({0} : Finset (Fin 2))) 0 ∧
      (axialVec ({0} : Finset (Fin 2)) : EuclideanSpace ℝ (Fin 2)) 0 = 1 ∧
      (axialVec ({0} : Finset (Fin 2)) : EuclideanSpace ℝ (Fin 2)) 1 = -1 ∧
      (∀ s ∈ Ioo (-ε) ε, s ≠ 0 → x s ≠ 0) ∧
      (∀ s ∈ Ioo (-ε) ε, symmPitchfork (Fin 2) (μ s, (x s : zeroSumSubspace (Fin 2))) = 0) := by
  obtain ⟨ε, μ, x, hε, hμ0, hx0, hμ_cd, hx_cd, hx_hd, hx_ne, hbr⟩ :=
    exists_equivariant_branching_symmPitchfork (Fin 2) ⟨0, Finset.mem_singleton_self 0⟩
      ⟨1, by decide⟩
  refine ⟨ε, μ, x, hε, hμ0, hx0, hμ_cd, hx_cd, hx_hd, ?_, ?_, hx_ne, hbr⟩
  · simp only [coe_axialVec_apply, Finset.mem_singleton, ↓reduceIte]; norm_cast
  · simp [coe_axialVec_apply]

/-- Non-transversal symmetric cubic obstruction map $G(\mu, w) = \mu^2 w + \Vert w \Vert^2 w$
on $\mathbb{R} \times \mathbf{1}_{V_o}^\perp$. -/
noncomputable def symmObstruction (V_o : Type*) [Fintype V_o]
    (p : ℝ × zeroSumSubspace V_o) : zeroSumSubspace V_o :=
  p.1 ^ 2 • p.2 + ‖p.2‖ ^ 2 • p.2

/-- Definitional unfolding of `Bifurcation.symmObstruction`. -/
theorem symmObstruction_def (V_o : Type*) [Fintype V_o] (p : ℝ × zeroSumSubspace V_o) :
    symmObstruction V_o p = p.1 ^ 2 • p.2 + ‖p.2‖ ^ 2 • p.2 := by rfl

/-- Pointwise evaluation of `Bifurcation.symmObstruction`. -/
@[simp, grind =] theorem symmObstruction_apply (V_o : Type*) [Fintype V_o] (μ : ℝ)
    (w : zeroSumSubspace V_o) : symmObstruction V_o (μ, w) = μ ^ 2 • w + ‖w‖ ^ 2 • w := by rfl

private lemma contDiff_symmObstruction (V_o : Type*) [Fintype V_o] :
    ContDiff ℝ (⊤ : ℕ∞ω) (symmObstruction V_o) :=
  ((contDiff_fst.pow 2).smul contDiff_snd).add
    (((contDiff_norm_sq ℝ).comp contDiff_snd).smul contDiff_snd)

private lemma spatialFDeriv_symmObstruction (V_o : Type*) [Fintype V_o] (μ : ℝ) :
    spatialFDeriv (𝕜 := ℝ) (symmObstruction V_o) 0 μ =
      μ ^ 2 • ContinuousLinearMap.id ℝ (zeroSumSubspace V_o) :=
  (hasFDerivAt_timeSlice ((contDiff_symmObstruction V_o).differentiable (by simp) (μ, 0))).unique
    (hasFDerivAt_iff_isLittleO_nhds_zero.mpr <| by
      simpa using (isLittleO_cubic_zero (E := zeroSumSubspace V_o)))

/-- **Sharpness witness**: for proper nonempty $A \subset V_o$, `symmObstruction V_o` satisfies
smoothness, trivial-branch vanishing, $S_{V_o}$-equivariance, and axial kernel dimension $1$ at
$\mu_0 = 0$, yet fails range transversality and admits no nontrivial branch. -/
theorem sharpness_symmObstruction_no_nontrivial_branch (V_o : Type*) [Fintype V_o]
    [DecidableEq V_o] {A : Finset V_o} (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) :
    ContDiff ℝ (⊤ : ℕ∞ω) (symmObstruction V_o) ∧
      IsTrivialBranch (symmObstruction V_o) ∧
      IsEquivariantOn (symmObstruction V_o) Set.univ (permZeroSumRep V_o)
        (permZeroSumRep V_o) (setStabilizer A) ∧
      (spatialFDeriv (𝕜 := ℝ) (symmObstruction V_o) 0 0).ker ⊓
        fixedSubspace (permZeroSumRep V_o) (setStabilizer A) = Submodule.span ℝ {axialVec A} ∧
      axialVec A ≠ 0 ∧
      (_root_.deriv (spatialFDeriv (𝕜 := ℝ) (symmObstruction V_o) 0) 0) (axialVec A) ∈
        (spatialFDeriv (𝕜 := ℝ) (symmObstruction V_o) 0 0).range ∧
      nontrivialSolutionSet (symmObstruction V_o) = ∅ ∧
      ¬ IsBifurcationPoint (symmObstruction V_o) 0 ∧
      ∀ (ε : ℝ) (μ : ℝ → ℝ)
        (x : ℝ → fixedSubspace (permZeroSumRep V_o) (setStabilizer A)),
        0 < ε →
        (∀ s ∈ Ioo (-ε) ε, symmObstruction V_o (μ s, (x s : zeroSumSubspace V_o)) = 0) →
        ∀ s ∈ Ioo (-ε) ε, x s = 0 := by
  have hsp0 : spatialFDeriv (𝕜 := ℝ) (symmObstruction V_o) 0 0 = 0 := by
    rw [spatialFDeriv_symmObstruction]; simp
  have hker : (spatialFDeriv (𝕜 := ℝ) (symmObstruction V_o) 0 0).ker ⊓
      fixedSubspace (permZeroSumRep V_o) (setStabilizer A) = Submodule.span ℝ {axialVec A} := by
    rw [hsp0]; ext w; simp [fixedSubspace_setStabilizer_eq_span_axialVec V_o A]
  have hd_sp : _root_.deriv (spatialFDeriv (𝕜 := ℝ) (symmObstruction V_o) 0) 0 = 0 := by
    rw [funext (spatialFDeriv_symmObstruction V_o)]
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).smul_const
      (ContinuousLinearMap.id ℝ (zeroSumSubspace V_o))).deriv
  have hzero_only : ∀ q : ℝ × zeroSumSubspace V_o, symmObstruction V_o q = 0 → q.2 = 0 :=
    fun ⟨μ, w⟩ hq ↦ (smul_eq_zero.mp (by simpa [symmObstruction, add_smul] using hq :
      (μ ^ 2 + ‖w‖ ^ 2) • w = 0)).elim
      (fun _ ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg μ, sq_nonneg ‖w‖]))) id
  have hnontriv : nontrivialSolutionSet (symmObstruction V_o) = ∅ := by
    ext q; simp only [mem_nontrivialSolutionSet_iff, mem_empty_iff_false, iff_false, not_and]
    exact fun hq hw ↦ hw (hzero_only q hq)
  refine ⟨contDiff_symmObstruction V_o, fun μ ↦ by simp,
    fun g _ μ w _ _ ↦ by simp [symmObstruction, map_add, map_smul],
    hker, axialVec_ne_zero hA hAc, by rw [hd_sp]; simp, hnontriv,
    not_isBifurcationPoint_of_nontrivialSolutionSet_eq_empty hnontriv 0,
    fun ε μ x _ hsol s hs ↦ Subtype.ext (hzero_only _ (hsol s hs))⟩

end SymmetricWitnesses

end Bifurcation
