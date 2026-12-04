/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.OpenMapping.DeWilde
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_5_1P1.ExpSchwartzModulated
public import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Monogenic Periodization Operators and Proposition 4.5.1.1 (1)–(6)

This module establishes the full monogenic periodization theory on an $\mathbb{R}_{>0}$-modulated
locally compact abelian group `(G, M)` with element $\gamma \in G$ satisfying $|\gamma|_G > 1$
and continuous character $\chi : G \to_t \mathbb{S}^1$:

- **Proposition 4.5.1.1 (1)**: The periodization operator
  $\Phi_\gamma : \mathcal{S}_E(G) \to_L \mathcal{S}(G/\gamma^{\mathbb{Z}})$ (`periodizeCLM`),
  defined by $(\Phi_\gamma f)(\bar{x}) = \sum_{k \in \mathbb{Z}} f(\gamma^k x)$, is continuous,
  surjective, open (via an explicit continuous linear right inverse `periodizeSectionCLM` built
  from a smooth $T$-periodic partition of unity), and maps the closed $G_1$-isotypic subspace
  $H^0(\chi|_{G_1}, \mathcal{S}_E(G))$ onto the closed $G_1$-isotypic subspace of
  $\mathcal{S}(G/\gamma^{\mathbb{Z}})$.
- **Proposition 4.5.1.1 (2)–(3)**: The character-projected periodization operator
  $\Phi_{\chi,\gamma} = \Phi_\gamma \circ \Phi_{\chi|_{G_1}}$ (`periodizeCharCLM`) lands in
  $\mathcal{S}(G/\gamma^{\mathbb{Z}})$ and is continuous, relatively open, with closed range.
- **Proposition 4.5.1.1 (4)–(6)**: The difference operator $P_\gamma(\phi)(x) = \phi(x) -
  \phi(\gamma x)$ has range equal to $\ker(\Phi_\gamma)$ (proved via the smoothly patched
  half-line telescoping operator `halfLineTelescopeFun`), hence closed range, commutes with
  $G_1$-isotypic projections, and determines the closures in both $\mathcal{S}_E(G)$ and
  $H^0(\chi|_{G_1}, \mathcal{S}_E(G))$ as $\ker(\Phi_\gamma)$ and
  $\ker(\Phi_{\chi,\gamma}) \cap H^0(\chi|_{G_1}, \mathcal{S}_E(G))$.
- **Remark 4.5.1.2 (Köthe's Open Mapping Theorem)**: Every continuous linear surjection from a
  De Wilde webbed locally convex space onto a Hausdorff final locally convex inductive limit of
  first-countable Baire spaces is open (`kothe_openMapping_finalLocallyConvex`), applying directly
  to maps $\mathcal{S}_E(G) \to_L \mathcal{S}(G/\gamma^{\mathbb{Z}})$ when $G$ is
  second-countable.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function MeasureTheory Set Topology
open scoped ComplexOrder ContDiff NNReal Uniformity

namespace PeriodicSchauder

open ModulatedBruhat

section MonogenicPeriodization

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  (M : ModulatedGroup G)

/-! ### Induced torus homomorphisms on $G / \gamma^{\mathbb{Z}}$ -/

/-- Auxiliary continuous homomorphism $G \to_t \mathbb{T}^{L.\mathrm{dim}+1}$ vanishing on
$\gamma^{\mathbb{Z}}$, obtained by shearing `L : TorusHom M.kerMod` along $\gamma_1$ and appending
the logarithmic circle coordinate $\log|x|_G / \log|\gamma|_G \bmod \mathbb{Z}$. -/
def quotientTorusLiftHom (γ : G) (L : TorusHom M.kerMod) :
    G →ₜ* Multiplicative (UnitAddTorus (Fin (L.dim + 1))) where
  toFun x := Multiplicative.ofAdd fun i : Fin (L.dim + 1) ↦
    Fin.lastCases (motive := fun _ ↦ UnitAddCircle)
      ((M.logMod x / M.logMod γ : ℝ) : UnitAddCircle)
      (fun j ↦ (Multiplicative.toAdd (L.proj (M.logSplitEquiv x).1)) j -
        (((M.logMod x / M.logMod γ) *
          torusLift (L.proj (M.logSplitEquiv γ).1) j : ℝ) : UnitAddCircle))
      i
  map_one' := by
    apply Multiplicative.toAdd.injective
    ext i
    rw [toAdd_ofAdd]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simp [map_one]
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    ext i
    change Fin.lastCases (motive := fun _ ↦ UnitAddCircle)
        ((M.logMod (x * y) / M.logMod γ : ℝ) : UnitAddCircle)
        (fun j ↦ (Multiplicative.toAdd (L.proj (M.logSplitEquiv (x * y)).1)) j -
          (((M.logMod (x * y) / M.logMod γ) *
            torusLift (L.proj (M.logSplitEquiv γ).1) j : ℝ) : UnitAddCircle)) i =
      Fin.lastCases (motive := fun _ ↦ UnitAddCircle)
        ((M.logMod x / M.logMod γ : ℝ) : UnitAddCircle)
        (fun j ↦ (Multiplicative.toAdd (L.proj (M.logSplitEquiv x).1)) j -
          (((M.logMod x / M.logMod γ) *
            torusLift (L.proj (M.logSplitEquiv γ).1) j : ℝ) : UnitAddCircle)) i +
      Fin.lastCases (motive := fun _ ↦ UnitAddCircle)
        ((M.logMod y / M.logMod γ : ℝ) : UnitAddCircle)
        (fun j ↦ (Multiplicative.toAdd (L.proj (M.logSplitEquiv y).1)) j -
          (((M.logMod y / M.logMod γ) *
            torusLift (L.proj (M.logSplitEquiv γ).1) j : ℝ) : UnitAddCircle)) i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.lastCases_last, M.logMod_mul, add_div, QuotientAddGroup.mk_add]
    · simp only [Fin.lastCases_castSucc, M.logSplitEquiv_mul, map_mul, toAdd_mul, Pi.add_apply,
        M.logMod_mul, add_div, add_mul, QuotientAddGroup.mk_add]
      abel
  continuous_toFun := by
    change Continuous (fun x : G ↦ fun i : Fin (L.dim + 1) ↦
      Fin.lastCases (motive := fun _ ↦ UnitAddCircle)
        ((M.logMod x / M.logMod γ : ℝ) : UnitAddCircle)
        (fun j ↦ (Multiplicative.toAdd (L.proj (M.logSplitEquiv x).1)) j -
          (((M.logMod x / M.logMod γ) *
            torusLift (L.proj (M.logSplitEquiv γ).1) j : ℝ) : UnitAddCircle)) i)
    refine continuous_pi fun i ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.lastCases_last]
      exact QuotientAddGroup.continuous_mk.comp (M.continuous_logMod.div_const (M.logMod γ))
    · simp only [Fin.lastCases_castSucc]
      have h1 : Continuous (fun x : G ↦
          (Multiplicative.toAdd (L.proj (M.logSplitEquiv x).1)) j) :=
        (continuous_apply j).comp
          (L.proj.continuous.comp (continuous_fst.comp M.logSplitEquiv.continuous))
      have h2 : Continuous (fun x : G ↦
          (((M.logMod x / M.logMod γ) *
            torusLift (L.proj (M.logSplitEquiv γ).1) j : ℝ) : UnitAddCircle)) :=
        QuotientAddGroup.continuous_mk.comp
          ((M.continuous_logMod.div_const (M.logMod γ)).mul_const
            (torusLift (L.proj (M.logSplitEquiv γ).1) j))
      exact h1.sub h2

omit [T2Space G] in
@[simp] theorem quotientTorusLiftHom_last (γ : G) (L : TorusHom M.kerMod) (x : G) :
    (Multiplicative.toAdd (quotientTorusLiftHom M γ L x)) (Fin.last L.dim) =
      ((M.logMod x / M.logMod γ : ℝ) : UnitAddCircle) := by
  change Fin.lastCases (motive := fun _ ↦ UnitAddCircle) _ _ (Fin.last L.dim) = _
  exact Fin.lastCases_last

omit [T2Space G] in
@[simp] theorem quotientTorusLiftHom_castSucc (γ : G) (L : TorusHom M.kerMod) (x : G)
    (j : Fin L.dim) :
    (Multiplicative.toAdd (quotientTorusLiftHom M γ L x)) j.castSucc =
      (Multiplicative.toAdd (L.proj (M.logSplitEquiv x).1)) j -
        (((M.logMod x / M.logMod γ) *
          torusLift (L.proj (M.logSplitEquiv γ).1) j : ℝ) : UnitAddCircle) := by
  change Fin.lastCases (motive := fun _ ↦ UnitAddCircle) _ _ j.castSucc = _
  exact Fin.lastCases_castSucc j

omit [T2Space G] in
theorem quotientTorusLiftHom_apply_γ (γ : G) (hγ : 1 < nnrealUnitsToReal (M.mod γ))
    (L : TorusHom M.kerMod) :
    quotientTorusLiftHom M γ L γ = 1 := by
  have hT : 0 < M.logMod γ := by simpa [M.logMod_def] using Real.log_pos hγ
  apply Multiplicative.toAdd.injective
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [quotientTorusLiftHom_last, div_self hT.ne']
    exact QuotientAddGroup.eq.mpr ⟨-1, by simp⟩
  · rw [quotientTorusLiftHom_castSucc, div_self hT.ne', one_mul]
    have hmk : L.proj (M.logSplitEquiv γ).1 =
        Multiplicative.ofAdd
          (fun r ↦ (torusLift (L.proj (M.logSplitEquiv γ).1) r : UnitAddCircle)) :=
      (mk_torusLift _).symm
    have hj := congrArg (fun t ↦ (Multiplicative.toAdd t) j) hmk
    rw [toAdd_ofAdd] at hj
    rw [hj, sub_self]; rfl

/-- Induced torus homomorphism $G / \gamma^{\mathbb{Z}} \to_t \mathbb{T}^{L.\mathrm{dim}+1}$
obtained by descending `quotientTorusLiftHom M γ L` to `ModulatedGroup.QuotientZPow γ`. -/
def quotientTorusHom (γ : G) (hγ : 1 < nnrealUnitsToReal (M.mod γ))
    (L : TorusHom M.kerMod) : TorusHom (ModulatedGroup.QuotientZPow γ) where
  dim := L.dim + 1
  proj :=
    { toMonoidHom := QuotientGroup.lift (ModulatedGroup.zpowSubgroup γ)
        (quotientTorusLiftHom M γ L).toMonoidHom fun x hx ↦ by
          obtain ⟨k, rfl⟩ := hx
          change quotientTorusLiftHom M γ L (γ ^ k) = 1
          rw [map_zpow, quotientTorusLiftHom_apply_γ M γ hγ L, one_zpow]
      continuous_toFun :=
        (QuotientGroup.isQuotientMap_mk (N := ModulatedGroup.zpowSubgroup γ)).continuous_iff.mpr
          (quotientTorusLiftHom M γ L).continuous }

omit [T2Space G] in
theorem quotientTorusHom_proj_mk (γ : G) (hγ : 1 < nnrealUnitsToReal (M.mod γ))
    (L : TorusHom M.kerMod) (x : G) :
    (quotientTorusHom M γ hγ L).proj (ModulatedGroup.quotientZPowMk γ x) =
      quotientTorusLiftHom M γ L x := rfl

/-! ### Step-level periodization identity and `periodizeCLM` ($\Phi_\gamma$) -/

omit [T2Space G] in
/-- Exact compatibility between step-level sheared periodization `periodizeTorusCLM` and the
$\gamma^{\mathbb{Z}}$-sum on $G$. -/
theorem periodizeTorusCLM_pullFun_eq_tsum (γ : G) (hγ : 1 < nnrealUnitsToReal (M.mod γ))
    (L : TorusHom M.kerMod) (F : ExpSchwartzTorusReal L.dim Unit) (x : G) :
    (quotientTorusHom M γ hγ L).pullFun
        (periodizeTorusCLM L.dim (torusLift (L.proj (M.logSplitEquiv γ).1)) (Real.log_pos hγ) F)
        (ModulatedGroup.quotientZPowMk γ x) =
      ∑' k : ℤ,
        evalTorusReal F (L.proj (M.logSplitEquiv (γ ^ k * x)).1) (M.logMod (γ ^ k * x)) := by
  set T : ℝ := M.logMod γ
  have hT : 0 < T := by simpa [T, M.logMod_def] using Real.log_pos hγ
  set aL : Fin L.dim → ℝ := torusLift (L.proj (M.logSplitEquiv γ).1)
  let qL : TorusHom (ModulatedGroup.QuotientZPow γ) := quotientTorusHom M γ hγ L
  let y : Fin (L.dim + 1) → ℝ := torusLift (qL.proj (ModulatedGroup.quotientZPowMk γ x))
  have hmky : qL.proj (ModulatedGroup.quotientZPowMk γ x) =
      Multiplicative.ofAdd (fun i ↦ (y i : UnitAddCircle)) := (mk_torusLift _).symm
  have hmky' : quotientTorusLiftHom M γ L x =
      Multiplicative.ofAdd (fun i ↦ (y i : UnitAddCircle)) := hmky
  let w : Fin L.dim → ℝ := Fin.init y
  let t : ℝ := y (Fin.last L.dim)
  have ht_eq : (t : UnitAddCircle) = ((M.logMod x / T : ℝ) : UnitAddCircle) := by
    have h1 := congrArg (fun s ↦ (Multiplicative.toAdd s) (Fin.last L.dim)) hmky'
    rw [quotientTorusLiftHom_last, toAdd_ofAdd] at h1
    exact h1.symm
  have hdiff_mem : M.logMod x / T - t ∈ AddSubgroup.zmultiples (1 : ℝ) := by
    have hq := QuotientAddGroup.eq.mp ht_eq
    simpa [sub_eq_add_neg, add_comm] using hq
  obtain ⟨k₀, hk₀⟩ := AddSubgroup.mem_zmultiples_iff.mp hdiff_mem
  have hlogx_div : M.logMod x / T = t + (k₀ : ℝ) := by
    have h1 : (k₀ : ℝ) = M.logMod x / T - t := by simpa using hk₀
    linarith
  have hlogx : M.logMod x = T * (t + (k₀ : ℝ)) := by
    rw [← hlogx_div, mul_div_cancel₀ _ hT.ne']
  have hproj_γ : L.proj (M.logSplitEquiv γ).1 =
      Multiplicative.ofAdd (fun j ↦ (aL j : UnitAddCircle)) := (mk_torusLift _).symm
  have hproj_x : L.proj (M.logSplitEquiv x).1 =
      Multiplicative.ofAdd (fun j ↦ ((w j + (t + (k₀ : ℝ)) * aL j : ℝ) : UnitAddCircle)) := by
    apply Multiplicative.toAdd.injective
    ext j
    have hj := congrArg (fun s ↦ (Multiplicative.toAdd s) j.castSucc) hmky'
    rw [quotientTorusLiftHom_castSucc, toAdd_ofAdd] at hj
    have hwj : (w j : UnitAddCircle) = (Multiplicative.toAdd (L.proj (M.logSplitEquiv x).1)) j -
        (((t + (k₀ : ℝ)) * aL j : ℝ) : UnitAddCircle) := by
      rw [← hlogx_div]
      exact hj.symm
    rw [toAdd_ofAdd, QuotientAddGroup.mk_add, hwj, sub_add_cancel]
  have hterm : ∀ k : ℤ,
      evalTorusReal F (L.proj (M.logSplitEquiv (γ ^ k * x)).1) (M.logMod (γ ^ k * x)) =
        F.toFun (w + (t + ((k + k₀ : ℤ) : ℝ)) • aL) () (T * (t + ((k + k₀ : ℤ) : ℝ))) := by
    intro k
    have hlogk : M.logMod (γ ^ k * x) = T * (t + ((k + k₀ : ℤ) : ℝ)) := by
      rw [M.logMod_mul, M.logMod_zpow, hlogx]; push_cast; ring
    have hprojk : L.proj (M.logSplitEquiv (γ ^ k * x)).1 =
        Multiplicative.ofAdd (fun j ↦ ((w + (t + ((k + k₀ : ℤ) : ℝ)) • aL) j : UnitAddCircle)) := by
      have hfst : (M.logSplitEquiv (γ ^ k * x)).1 =
          ((M.logSplitEquiv γ).1) ^ k * (M.logSplitEquiv x).1 := by
        simp [M.logSplitEquiv_fst, map_mul, map_zpow]
      rw [hfst, map_mul, map_zpow, hproj_γ, hproj_x]
      apply Multiplicative.toAdd.injective
      ext j
      rw [toAdd_mul, toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd, Pi.add_apply, Pi.smul_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul,
        ← QuotientAddGroup.mk_add]
      congr 1; push_cast; ring
    rw [hprojk, hlogk, evalTorusReal_mk]
  have htsum_eq :
      (∑' k : ℤ, evalTorusReal F (L.proj (M.logSplitEquiv (γ ^ k * x)).1) (M.logMod (γ ^ k * x))) =
        ∑' k : ℤ, F.toFun (w + (t + (k : ℝ)) • aL) () (T * (t + (k : ℝ))) := by
    simp_rw [hterm]
    exact (Equiv.addRight k₀).tsum_eq fun m : ℤ ↦
      F.toFun (w + (t + (m : ℝ)) • aL) () (T * (t + (m : ℝ)))
  have hT_eq : Real.log (nnrealUnitsToReal (M.mod γ)) = T := by simp [T, M.logMod_def]
  simp_rw [← hT_eq] at htsum_eq
  rw [htsum_eq]
  let P : SmoothTorusFin (L.dim + 1) Unit := periodizeTorusCLM L.dim aL (Real.log_pos hγ) F
  change P.evalTorus (qL.proj (ModulatedGroup.quotientZPowMk γ x), ()) = _
  rw [hmky, SmoothTorusFin.evalTorus_mk]
  exact periodizeTorusCLM_toFun.{0, 0} L.dim aL (Real.log_pos hγ) F y

/-- Every function in `ExpSchwartzModulated M` is summable along the $\gamma^{\mathbb{Z}}$-orbit
of any `x : G` when $|\gamma|_G > 1$. -/
theorem summable_zpow_mul (γ : G) (hγ : 1 < nnrealUnitsToReal (M.mod γ))
    (f : ExpSchwartzModulated M) (x : G) :
    Summable fun k : ℤ ↦ f.toFun (γ ^ k * x) := by
  obtain ⟨L, F, hF⟩ := f.exists_factor'
  have hT : 0 < M.logMod γ := by simpa [M.logMod_def] using Real.log_pos hγ
  have hbd := (summable_exp_neg_mul_abs (c := 1) (T := M.logMod γ) zero_lt_one hT
    (M.logMod x)).mul_left (ExpSchwartzTorusReal.seminorm ℂ L.dim Unit 1 0 F)
  refine Summable.of_norm_bounded hbd fun k ↦ ?_
  rw [hF (γ ^ k * x)]
  have hsem := ExpSchwartzTorusReal.norm_toFun_le_seminorm F 1
    (torusLift (L.proj (M.logSplitEquiv (γ ^ k * x)).1)) () (M.logMod (γ ^ k * x))
  have hlog : M.logMod (γ ^ k * x) = M.logMod x + (k : ℝ) * M.logMod γ := by
    rw [M.logMod_mul, M.logMod_zpow, add_comm]
  rw [hlog, Nat.cast_one, one_mul] at hsem
  change ‖F.toFun (torusLift (L.proj (M.logSplitEquiv (γ ^ k * x)).1)) ()
    (M.logMod (γ ^ k * x))‖ ≤ _
  rw [hlog, neg_mul, one_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _),
    mul_comm]
  exact hsem

/-- Underlying linear map of the periodization operator $\Phi_\gamma$
(Equations (4.5.1.1)–(4.5.1.2)). -/
def periodizeLM (γ : G) (hγ : 1 < nnrealUnitsToReal (M.mod γ)) :
    ExpSchwartzModulated M →ₗ[ℂ] SchwartzBruhatCompact (ModulatedGroup.QuotientZPow γ) where
  toFun f :=
    { toFun := Quotient.lift (fun x : G ↦ ∑' k : ℤ, f.toFun (γ ^ k * x)) fun x y hxy ↦ by
        obtain ⟨m, hm⟩ : x⁻¹ * y ∈ ModulatedGroup.zpowSubgroup γ :=
          (QuotientGroup.leftRel_apply).mp hxy
        have hyx : y = γ ^ m * x := by
          have hm' : γ ^ m = x⁻¹ * y := hm
          calc y = x * (x⁻¹ * y) := by group
            _ = x * γ ^ m := by rw [← hm']
            _ = γ ^ m * x := mul_comm _ _
        rw [hyx]
        refine ((Equiv.addRight m).tsum_eq fun r : ℤ ↦ f.toFun (γ ^ r * x)).symm.trans ?_
        refine tsum_congr fun k ↦ ?_
        change f.toFun (γ ^ (k + m) * x) = f.toFun (γ ^ k * (γ ^ m * x))
        rw [zpow_add, mul_assoc]
      exists_factor' := by
        obtain ⟨L, F, hF⟩ := f.exists_factor'
        refine ⟨quotientTorusHom M γ hγ L,
          periodizeTorusCLM L.dim (torusLift (L.proj (M.logSplitEquiv γ).1)) (Real.log_pos hγ) F,
          fun q ↦ ?_⟩
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        exact (tsum_congr fun k ↦ hF (γ ^ k * x)).trans
          (periodizeTorusCLM_pullFun_eq_tsum M γ hγ L F x).symm }
  map_add' f₁ f₂ := SchwartzBruhatCompact.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    exact (summable_zpow_mul M γ hγ f₁ x).tsum_add (summable_zpow_mul M γ hγ f₂ x)
  map_smul' c f := SchwartzBruhatCompact.ext fun q ↦ by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    change (∑' k : ℤ, c * f.toFun (γ ^ k * x)) = c * ∑' k : ℤ, f.toFun (γ ^ k * x)
    exact tsum_mul_left

/-- The continuous monogenic periodization operator
$\Phi_\gamma : \mathcal{S}_E(G) \to_L \mathcal{S}(G/\gamma^{\mathbb{Z}})$
(Proposition 4.5.1.1 (1), Equations (4.5.1.1)–(4.5.1.2)). -/
def periodizeCLM (γ : G) (hγ : 1 < nnrealUnitsToReal (M.mod γ)) :
    ExpSchwartzModulated M →L[ℂ] SchwartzBruhatCompact (ModulatedGroup.QuotientZPow γ) where
  toLinearMap := periodizeLM M γ hγ
  cont :=
    (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
      (fun L : TorusHom M.kerMod ↦ (ExpSchwartzModulated.stepMap M L).restrictScalars ℝ)
      (periodizeLM M γ hγ)).mpr fun L ↦ by
      let qL := quotientTorusHom M γ hγ L
      let P : ExpSchwartzTorusReal L.dim Unit →L[ℂ] SmoothTorusFin (L.dim + 1) Unit :=
        periodizeTorusCLM L.dim (torusLift (L.proj (M.logSplitEquiv γ).1)) (Real.log_pos hγ)
      have hEq : (periodizeLM M γ hγ ∘ fun F : ExpSchwartzTorusReal L.dim Unit ↦
          ExpSchwartzModulated.stepMap M L F) = (SchwartzBruhatCompact.stepCLM qL).comp P := by
        funext F; apply SchwartzBruhatCompact.ext; intro q
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
        exact (periodizeTorusCLM_pullFun_eq_tsum M γ hγ L F x).symm
      change Continuous (periodizeLM M γ hγ ∘
        fun F : ExpSchwartzTorusReal L.dim Unit ↦ ExpSchwartzModulated.stepMap M L F)
      rw [hEq]
      exact ((SchwartzBruhatCompact.stepCLM qL).comp P).continuous

/-- Pointwise $\mathbb{Z}$-sum formula for `periodizeCLM` (Equation (4.5.1.2)). -/
theorem periodizeCLM_toFun (γ : G) (hγ : 1 < nnrealUnitsToReal (M.mod γ))
    (f : ExpSchwartzModulated M) (x : G) :
    (periodizeCLM M γ hγ f).toFun (ModulatedGroup.quotientZPowMk γ x) =
      ∑' k : ℤ, f.toFun (γ ^ k * x) := rfl

/-! ### Explicit continuous linear right inverse $\Sigma_\gamma$, surjectivity, and openness -/

/-- Canonical continuous inclusion $G_1 \hookrightarrow G$. -/
def kerModIncl : M.kerMod →ₜ* G where
  toFun g := g.1
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val

omit [T2Space G] in
/-- Any torus homomorphism $L' : G/\gamma^{\mathbb{Z}} \to_t \mathbb{T}^d$ decomposes along
$G \simeq_t G_1 \times \mathbb{R}$ into its restriction on $G_1$ plus a linear velocity
$u \mapsto u \cdot v$ on $\mathbb{R}$. -/
theorem exists_quotient_torusHom_velocity (γ : G)
    (L' : TorusHom (ModulatedGroup.QuotientZPow γ)) :
    ∃ v : Fin L'.dim → ℝ, ∀ x : G,
      L'.proj (ModulatedGroup.quotientZPowMk γ x) =
        L'.proj (ModulatedGroup.quotientZPowMk γ ((M.logSplitEquiv x).1 : G)) *
        Multiplicative.ofAdd (fun i ↦ ((M.logMod x * v i : ℝ) : UnitAddCircle)) := by
  have hcoord : ∀ i : Fin L'.dim, ∃ v : ℝ, ∀ u : ℝ,
      (Multiplicative.toAdd (L'.proj (ModulatedGroup.quotientZPowMk γ (M.expSec u)))) i =
        ((v * u : ℝ) : UnitAddCircle) := fun i ↦ by
    let φ : ℝ →+ UnitAddCircle :=
      { toFun := fun u ↦
          (Multiplicative.toAdd (L'.proj (ModulatedGroup.quotientZPowMk γ (M.expSec u)))) i
        map_zero' := by simp
        map_add' := fun u w ↦ by simp [M.expSec_add, map_mul] }
    have hφ_cont : Continuous φ :=
      ((continuous_apply i).comp L'.proj.continuous).comp
        ((ModulatedGroup.quotientZPowMk γ).continuous.comp M.continuous_expSec)
    exact (exists_unique_hom_real_unitAddCircle φ hφ_cont).exists
  choose v hv using hcoord
  refine ⟨v, fun x ↦ ?_⟩
  have hrec : x = ((M.logSplitEquiv x).1 : G) * M.expSec (M.logMod x) := by
    have hr := M.logSplitEquiv.symm_apply_apply x
    simpa only [M.logSplitEquiv_symm_apply, M.logSplitEquiv_snd] using hr.symm
  nth_rw 1 [hrec]
  rw [map_mul, map_mul]
  congr 1
  apply Multiplicative.toAdd.injective
  ext i
  rw [hv i (M.logMod x), mul_comm]
  rfl

/-- Underlying linear map of the smooth partition-of-unity right inverse $\Sigma_\gamma$ to
$\Phi_\gamma$. -/
def periodizeSectionLM (γ : G) (hγ : 1 < nnrealUnitsToReal (M.mod γ)) :
    SchwartzBruhatCompact (ModulatedGroup.QuotientZPow γ) →ₗ[ℂ] ExpSchwartzModulated M where
  toFun h :=
    { toFun := fun x ↦
        (periodicPartitionOfUnity (Real.log_pos hγ) (M.logMod x) : ℂ) *
          h.toFun (ModulatedGroup.quotientZPowMk γ x)
      exists_factor' := by
        let T₀ : ℝ := Real.log (nnrealUnitsToReal (M.mod γ))
        have hT : 0 < T₀ := Real.log_pos hγ
        let η : ℝ → ℂ := fun u ↦ (periodicPartitionOfUnity hT u : ℂ)
        have hη_sm : ContDiff ℝ ∞ η :=
          Complex.ofRealCLM.contDiff.comp (contDiff_periodicPartitionOfUnity hT)
        have hη_supp : ∀ u : ℝ, T₀ < |u| → η u = 0 := fun u hu ↦ by
          simp [η, periodicPartitionOfUnity_eq_zero_of_abs_ge hT hu.le]
        obtain ⟨L', H, hH⟩ := h.exists_factor'
        obtain ⟨v, hv⟩ := exists_quotient_torusHom_velocity M γ L'
        let L₁ : TorusHom M.kerMod :=
          L'.comp ((ModulatedGroup.quotientZPowMk γ).comp (kerModIncl M))
        refine ⟨L₁, SmoothTorusFin.mulSmoothCompactCLM η hη_sm T₀ hη_supp v H,
          fun x ↦ ?_⟩
        rw [hH (ModulatedGroup.quotientZPowMk γ x)]
        change η (M.logMod x) * H.evalTorus (L'.proj (ModulatedGroup.quotientZPowMk γ x), ()) = _
        let z : Fin L'.dim → ℝ := torusLift (L₁.proj (M.logSplitEquiv x).1)
        have hmk1 : L₁.proj (M.logSplitEquiv x).1 =
            Multiplicative.ofAdd (fun i ↦ (z i : UnitAddCircle)) := (mk_torusLift _).symm
        have hmkx : L'.proj (ModulatedGroup.quotientZPowMk γ x) =
            Multiplicative.ofAdd (fun i ↦ ((z + M.logMod x • v) i : UnitAddCircle)) := by
          rw [hv x]
          have hL1 : L'.proj (ModulatedGroup.quotientZPowMk γ ((M.logSplitEquiv x).1 : G)) =
              L₁.proj (M.logSplitEquiv x).1 := rfl
          rw [hL1, hmk1]
          apply Multiplicative.toAdd.injective
          ext i
          change (z i : UnitAddCircle) + ((M.logMod x * v i : ℝ) : UnitAddCircle) = _
          rw [toAdd_ofAdd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← QuotientAddGroup.mk_add]
        rw [hmkx, SmoothTorusFin.evalTorus_mk]
        change η (M.logMod x) * H.toFun (z + M.logMod x • v) () =
          evalTorusReal (d := L'.dim)
            (SmoothTorusFin.mulSmoothCompactCLM η hη_sm T₀ hη_supp v H)
            (L₁.proj (M.logSplitEquiv x).1) (M.logMod x)
        rw [hmk1, evalTorusReal_mk, SmoothTorusFin.mulSmoothCompactCLM_toFun] }
  map_add' h₁ h₂ := ExpSchwartzModulated.ext fun x ↦ mul_add _ _ _
  map_smul' c h := ExpSchwartzModulated.ext fun x ↦ by
    change (periodicPartitionOfUnity (Real.log_pos hγ) (M.logMod x) : ℂ) *
        (c * h.toFun (ModulatedGroup.quotientZPowMk γ x)) =
      c * ((periodicPartitionOfUnity (Real.log_pos hγ) (M.logMod x) : ℂ) *
        h.toFun (ModulatedGroup.quotientZPowMk γ x))
    ring

/-- Explicit continuous linear right inverse
$\Sigma_\gamma : \mathcal{S}(G/\gamma^{\mathbb{Z}}) \to_L \mathcal{S}_E(G)$ to $\Phi_\gamma$,
given by $(\Sigma_\gamma h)(x) = \eta(\log|x|_G) h(\bar{x})$ where $\eta$ is a smooth
$\log|\gamma|_G$-periodic partition of unity. -/
def periodizeSectionCLM (γ : G) (hγ : 1 < nnrealUnitsToReal (M.mod γ)) :
    SchwartzBruhatCompact (ModulatedGroup.QuotientZPow γ) →L[ℂ] ExpSchwartzModulated M where
  toLinearMap := periodizeSectionLM M γ hγ
  cont :=
    (TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp
      (fun L' : TorusHom (ModulatedGroup.QuotientZPow γ) ↦
        (SchwartzBruhatCompact.stepMap L').restrictScalars ℝ)
      (periodizeSectionLM M γ hγ)).mpr fun L' ↦ by
      let T₀ : ℝ := Real.log (nnrealUnitsToReal (M.mod γ))
      have hT : 0 < T₀ := Real.log_pos hγ
      let η : ℝ → ℂ := fun u ↦ (periodicPartitionOfUnity hT u : ℂ)
      have hη_sm : ContDiff ℝ ∞ η :=
        Complex.ofRealCLM.contDiff.comp (contDiff_periodicPartitionOfUnity hT)
      have hη_supp : ∀ u : ℝ, T₀ < |u| → η u = 0 := fun u hu ↦ by
        simp [η, periodicPartitionOfUnity_eq_zero_of_abs_ge hT hu.le]
      obtain ⟨v, hv⟩ := exists_quotient_torusHom_velocity M γ L'
      let L₁ : TorusHom M.kerMod :=
        L'.comp ((ModulatedGroup.quotientZPowMk γ).comp (kerModIncl M))
      let liftStep : SmoothTorusFin L'.dim Unit →L[ℂ] ExpSchwartzTorusReal L'.dim Unit :=
        SmoothTorusFin.mulSmoothCompactCLM η hη_sm T₀ hη_supp v
      have hEq : (periodizeSectionLM M γ hγ ∘ fun H : SmoothTorusFin L'.dim Unit ↦
          SchwartzBruhatCompact.stepMap L' H) =
          (ExpSchwartzModulated.stepCLM M L₁).comp liftStep := by
        funext H; apply ExpSchwartzModulated.ext; intro x
        change η (M.logMod x) * H.evalTorus (L'.proj (ModulatedGroup.quotientZPowMk γ x), ()) =
          evalTorusReal (d := L'.dim) (liftStep H) (L₁.proj (M.logSplitEquiv x).1) (M.logMod x)
        let z : Fin L'.dim → ℝ := torusLift (L₁.proj (M.logSplitEquiv x).1)
        have hmk1 : L₁.proj (M.logSplitEquiv x).1 =
            Multiplicative.ofAdd (fun i ↦ (z i : UnitAddCircle)) := (mk_torusLift _).symm
        have hmkx : L'.proj (ModulatedGroup.quotientZPowMk γ x) =
            Multiplicative.ofAdd (fun i ↦ ((z + M.logMod x • v) i : UnitAddCircle)) := by
          rw [hv x]
          have hL1 : L'.proj (ModulatedGroup.quotientZPowMk γ ((M.logSplitEquiv x).1 : G)) =
              L₁.proj (M.logSplitEquiv x).1 := rfl
          rw [hL1, hmk1]
          apply Multiplicative.toAdd.injective
          ext i
          change (z i : UnitAddCircle) + ((M.logMod x * v i : ℝ) : UnitAddCircle) = _
          rw [toAdd_ofAdd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← QuotientAddGroup.mk_add]
        rw [hmkx, hmk1, SmoothTorusFin.evalTorus_mk, evalTorusReal_mk]
        rfl
      change Continuous (periodizeSectionLM M γ hγ ∘
        fun H : SmoothTorusFin L'.dim Unit ↦ SchwartzBruhatCompact.stepMap L' H)
      rw [hEq]
      exact ((ExpSchwartzModulated.stepCLM M L₁).comp liftStep).continuous

@[simp] theorem periodizeSectionCLM_toFun (γ : G) (hγ : 1 < nnrealUnitsToReal (M.mod γ))
    (h : SchwartzBruhatCompact (ModulatedGroup.QuotientZPow γ)) (x : G) :
    (periodizeSectionCLM M γ hγ h).toFun x =
      (periodicPartitionOfUnity (Real.log_pos hγ) (M.logMod x) : ℂ) *
        h.toFun (ModulatedGroup.quotientZPowMk γ x) := rfl

/-- `periodizeSectionCLM` is a continuous linear right inverse to `periodizeCLM`. -/
theorem periodizeCLM_comp_periodizeSectionCLM (γ : G) (hγ : 1 < nnrealUnitsToReal (M.mod γ)) :
    (periodizeCLM M γ hγ).comp (periodizeSectionCLM M γ hγ) =
      ContinuousLinearMap.id ℂ (SchwartzBruhatCompact (ModulatedGroup.QuotientZPow γ)) := by
  ext h q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  change (∑' k : ℤ, (periodicPartitionOfUnity (Real.log_pos hγ) (M.logMod (γ ^ k * x)) : ℂ) *
      h.toFun (ModulatedGroup.quotientZPowMk γ (γ ^ k * x))) =
    h.toFun (ModulatedGroup.quotientZPowMk γ x)
  let T₀ : ℝ := Real.log (nnrealUnitsToReal (M.mod γ))
  have hT : 0 < T₀ := Real.log_pos hγ
  have hT_eq : M.logMod γ = T₀ := by simp [T₀, M.logMod_def]
  have hsum_eq :
      (∑' k : ℤ, (periodicPartitionOfUnity (Real.log_pos hγ) (M.logMod (γ ^ k * x)) : ℂ) *
        h.toFun (ModulatedGroup.quotientZPowMk γ (γ ^ k * x))) =
      ∑' k : ℤ, (periodicPartitionOfUnity hT (M.logMod x + (k : ℝ) * T₀) : ℂ) *
        h.toFun (ModulatedGroup.quotientZPowMk γ x) := tsum_congr fun k ↦ by
    rw [M.logMod_mul, M.logMod_zpow, hT_eq, add_comm, ModulatedGroup.quotientZPowMk_mul_zpow]
  rw [hsum_eq, tsum_mul_right, ← Complex.ofReal_tsum,
    tsum_periodicPartitionOfUnity hT (M.logMod x), Complex.ofReal_one, one_mul]

/-- Any continuous linear map admitting a continuous linear right inverse is an open map. -/
theorem isOpenMap_of_rightInverse {E F : Type*}
    [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]
    (Φ : E →L[ℂ] F) (Sinv : F →L[ℂ] E) (hright : ∀ y : F, Φ (Sinv y) = y) :
    IsOpenMap Φ := by
  intro U hU
  have hEq : Φ '' U = ⋃ z : {z : E // Φ z = 0}, (fun y : F ↦ Sinv y + z.1) ⁻¹' U := by
    ext y
    simp only [Set.mem_image, Set.mem_iUnion, Set.mem_preimage]
    constructor
    · rintro ⟨x, hxU, rfl⟩
      refine ⟨⟨x - Sinv (Φ x), by rw [map_sub, hright, sub_self]⟩, ?_⟩
      simpa [add_sub_cancel] using hxU
    · rintro ⟨⟨z, hz⟩, hmem⟩
      exact ⟨Sinv y + z, hmem, by rw [map_add, hright, hz, add_zero]⟩
  rw [hEq]
  exact isOpen_iUnion fun z ↦ hU.preimage (Sinv.continuous.add continuous_const)

/-- **Proposition 4.5.1.1 (1) (surjectivity)**: $\Phi_\gamma : \mathcal{S}_E(G) \to
\mathcal{S}(G/\gamma^{\mathbb{Z}})$ is surjective. -/
theorem surjective_periodizeCLM (γ : G) (hγ : 1 < nnrealUnitsToReal (M.mod γ)) :
    Function.Surjective (periodizeCLM M γ hγ) := fun h ↦
  ⟨periodizeSectionCLM M γ hγ h,
    DFunLike.congr_fun (periodizeCLM_comp_periodizeSectionCLM M γ hγ) h⟩

/-- **Remark 4.5.1.2 (openness of $\Phi_\gamma$)**: $\Phi_\gamma : \mathcal{S}_E(G) \to
\mathcal{S}(G/\gamma^{\mathbb{Z}})$ is an open mapping. -/
theorem isOpenMap_periodizeCLM (γ : G) (hγ : 1 < nnrealUnitsToReal (M.mod γ)) :
    IsOpenMap (periodizeCLM M γ hγ) :=
  isOpenMap_of_rightInverse (periodizeCLM M γ hγ) (periodizeSectionCLM M γ hγ) fun h ↦
    DFunLike.congr_fun (periodizeCLM_comp_periodizeSectionCLM M γ hγ) h

/-! ### $G_1$-isotypic subspace on $G/\gamma^{\mathbb{Z}}$ and Proposition 4.5.1.1 (1)–(3) -/

/-- The $G_1$-isotypic subspace of $\mathcal{S}(G/\gamma^{\mathbb{Z}})$ consisting of functions
satisfying $h(\bar{g} \cdot q) = \chi(g) h(q)$ for all $g \in G_1$ and
$q \in G/\gamma^{\mathbb{Z}}$. -/
def isotypicQuotientSubmodule (γ : G) (χ : G →ₜ* Circle) :
    Submodule ℂ (SchwartzBruhatCompact (ModulatedGroup.QuotientZPow γ)) where
  carrier := {h | ∀ (g : M.kerMod) (q : ModulatedGroup.QuotientZPow γ),
    h.toFun (M.kerModQuotientAction γ g q) = (χ (g : G) : ℂ) * h.toFun q}
  add_mem' {h₁ h₂} h₁m h₂m g q := by simp [h₁m g q, h₂m g q, mul_add]
  zero_mem' _ _ := by simp
  smul_mem' c {h} hm g q := by simp [hm g q]; ring

omit [T2Space G] in
/-- `isotypicQuotientSubmodule M γ χ` is closed in $\mathcal{S}(G/\gamma^{\mathbb{Z}})$. -/
theorem isClosed_isotypicQuotientSubmodule (γ : G) (χ : G →ₜ* Circle) :
    IsClosed (isotypicQuotientSubmodule M γ χ :
      Set (SchwartzBruhatCompact (ModulatedGroup.QuotientZPow γ))) := by
  have hEq : (isotypicQuotientSubmodule M γ χ :
      Set (SchwartzBruhatCompact (ModulatedGroup.QuotientZPow γ))) =
      ⋂ (g : M.kerMod) (q : ModulatedGroup.QuotientZPow γ),
        {h | h.toFun (M.kerModQuotientAction γ g q) = (χ (g : G) : ℂ) * h.toFun q} := by
    ext h; simp [isotypicQuotientSubmodule]
  rw [hEq]
  exact isClosed_iInter fun g ↦ isClosed_iInter fun q ↦
    isClosed_eq (SchwartzBruhatCompact.continuous_eval (M.kerModQuotientAction γ g q))
      (continuous_const.mul (SchwartzBruhatCompact.continuous_eval q))

/-- $\Phi_\gamma$ maps $H^0(\chi|_{G_1}, \mathcal{S}_E(G))$ into
`isotypicQuotientSubmodule M γ χ`. -/
theorem periodizeCLM_mem_isotypicQuotient (γ : G) (hγ : 1 < nnrealUnitsToReal (M.mod γ))
    (χ : G →ₜ* Circle) {f : ExpSchwartzModulated M}
    (hf : f ∈ ExpSchwartzModulated.isotypicSubmodule M χ) :
    periodizeCLM M γ hγ f ∈ isotypicQuotientSubmodule M γ χ := by
  intro g q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  change (periodizeCLM M γ hγ f).toFun (ModulatedGroup.quotientZPowMk γ ((g : G) * x)) =
    (χ (g : G) : ℂ) * (periodizeCLM M γ hγ f).toFun (ModulatedGroup.quotientZPowMk γ x)
  rw [periodizeCLM_toFun, periodizeCLM_toFun, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [mul_left_comm (γ ^ k) (g : G) x]
  exact hf g (γ ^ k * x)

/-- $\Sigma_\gamma$ maps `isotypicQuotientSubmodule M γ χ` into
$H^0(\chi|_{G_1}, \mathcal{S}_E(G))$. -/
theorem periodizeSectionCLM_mem_isotypic (γ : G) (hγ : 1 < nnrealUnitsToReal (M.mod γ))
    (χ : G →ₜ* Circle) {h : SchwartzBruhatCompact (ModulatedGroup.QuotientZPow γ)}
    (hh : h ∈ isotypicQuotientSubmodule M γ χ) :
    periodizeSectionCLM M γ hγ h ∈ ExpSchwartzModulated.isotypicSubmodule M χ := by
  intro g x
  rw [periodizeSectionCLM_toFun, periodizeSectionCLM_toFun, M.logMod_mul, M.logMod_of_mem_kerMod,
    zero_add, ← M.kerModQuotientAction_mk γ g x, hh g (ModulatedGroup.quotientZPowMk γ x)]
  ring

/-- **Proposition 4.5.1.1 (1) (exact image of $G_1$-isotypic subspace)**:
$\Phi_\gamma(H^0(\chi|_{G_1}, \mathcal{S}_E(G))) = H^0(\chi|_{G_1},
\mathcal{S}(G/\gamma^{\mathbb{Z}}))$. -/
theorem image_periodize_isotypic_eq (γ : G) (hγ : 1 < nnrealUnitsToReal (M.mod γ))
    (χ : G →ₜ* Circle) :
    (periodizeCLM M γ hγ) '' (ExpSchwartzModulated.isotypicSubmodule M χ :
        Set (ExpSchwartzModulated M)) =
      (isotypicQuotientSubmodule M γ χ :
        Set (SchwartzBruhatCompact (ModulatedGroup.QuotientZPow γ))) := by
  ext h
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact periodizeCLM_mem_isotypicQuotient M γ hγ χ hf
  · intro hh
    exact ⟨periodizeSectionCLM M γ hγ h, periodizeSectionCLM_mem_isotypic M γ hγ χ hh,
      DFunLike.congr_fun (periodizeCLM_comp_periodizeSectionCLM M γ hγ) h⟩

/-- **Proposition 4.5.1.1 (1) (closedness of isotypic image)**:
$\Phi_\gamma(H^0(\chi|_{G_1}, \mathcal{S}_E(G)))$ is a closed subspace of
$\mathcal{S}(G/\gamma^{\mathbb{Z}})$. -/
theorem isClosed_image_periodize_isotypic (γ : G) (hγ : 1 < nnrealUnitsToReal (M.mod γ))
    (χ : G →ₜ* Circle) :
    IsClosed ((periodizeCLM M γ hγ) '' (ExpSchwartzModulated.isotypicSubmodule M χ :
      Set (ExpSchwartzModulated M))) := by
  rw [image_periodize_isotypic_eq M γ hγ χ]
  exact isClosed_isotypicQuotientSubmodule M γ χ

/-- **Proposition 4.5.1.1 (2)**: The character-projected periodization operator
$\Phi_{\chi,\gamma} := \Phi_\gamma \circ \Phi_{\chi|_{G_1}} : \mathcal{S}_E(G) \to_L
\mathcal{S}(G/\gamma^{\mathbb{Z}})$. -/
def periodizeCharCLM [MeasurableSpace M.kerMod] [BorelSpace M.kerMod]
    (γ : G) (hγ : 1 < nnrealUnitsToReal (M.mod γ)) (χ : G →ₜ* Circle) :
    ExpSchwartzModulated M →L[ℂ] SchwartzBruhatCompact (ModulatedGroup.QuotientZPow γ) :=
  (periodizeCLM M γ hγ).comp (ExpSchwartzModulated.isotypicProjCLM M χ)

/-- Explicit sum-integral formula for $\Phi_{\chi,\gamma}(f)$. -/
theorem periodizeCharCLM_toFun [MeasurableSpace M.kerMod] [BorelSpace M.kerMod]
    (γ : G) (hγ : 1 < nnrealUnitsToReal (M.mod γ)) (χ : G →ₜ* Circle)
    (f : ExpSchwartzModulated M) (x : G) :
    (periodizeCharCLM M γ hγ χ f).toFun (ModulatedGroup.quotientZPowMk γ x) =
      ∑' k : ℤ, ∫ g : M.kerMod, (((χ (g : G))⁻¹ : Circle) : ℂ) *
        f.toFun ((g : G) * (γ ^ k * x)) ∂(TauCeti.haarProb M.kerMod) := by
  change (periodizeCLM M γ hγ (ExpSchwartzModulated.isotypicProjCLM M χ f)).toFun
    (ModulatedGroup.quotientZPowMk γ x) = _
  rw [periodizeCLM_toFun]
  exact tsum_congr fun k ↦ ExpSchwartzModulated.isotypicProjCLM_toFun M χ f (γ ^ k * x)

/-- Exact range of $\Phi_{\chi,\gamma}$:
$\mathrm{range}(\Phi_{\chi,\gamma}) = H^0(\chi|_{G_1}, \mathcal{S}(G/\gamma^{\mathbb{Z}}))$. -/
theorem range_periodizeCharCLM [MeasurableSpace M.kerMod] [BorelSpace M.kerMod]
    (γ : G) (hγ : 1 < nnrealUnitsToReal (M.mod γ)) (χ : G →ₜ* Circle) :
    LinearMap.range (periodizeCharCLM M γ hγ χ).toLinearMap =
      isotypicQuotientSubmodule M γ χ := by
  ext h
  constructor
  · rintro ⟨f, rfl⟩
    exact periodizeCLM_mem_isotypicQuotient M γ hγ χ
      (ExpSchwartzModulated.isotypicProjCLM_mem M χ f)
  · intro hh
    refine ⟨periodizeSectionCLM M γ hγ h, ?_⟩
    change periodizeCLM M γ hγ (ExpSchwartzModulated.isotypicProjCLM M χ
      (periodizeSectionCLM M γ hγ h)) = h
    rw [ExpSchwartzModulated.isotypicProjCLM_eq_self_of_mem M χ
      (periodizeSectionCLM_mem_isotypic M γ hγ χ hh)]
    exact DFunLike.congr_fun (periodizeCLM_comp_periodizeSectionCLM M γ hγ) h

/-- **Proposition 4.5.1.1 (3) (closed range)**: $\Phi_{\chi,\gamma}$ has closed range in
$\mathcal{S}(G/\gamma^{\mathbb{Z}})$. -/
theorem isClosed_range_periodizeCharCLM [MeasurableSpace M.kerMod] [BorelSpace M.kerMod]
    (γ : G) (hγ : 1 < nnrealUnitsToReal (M.mod γ)) (χ : G →ₜ* Circle) :
    IsClosed (LinearMap.range (periodizeCharCLM M γ hγ χ).toLinearMap :
      Set (SchwartzBruhatCompact (ModulatedGroup.QuotientZPow γ))) := by
  rw [range_periodizeCharCLM M γ hγ χ]
  exact isClosed_isotypicQuotientSubmodule M γ χ

/-- **Proposition 4.5.1.1 (3) (relative openness)**: $\Phi_{\chi,\gamma}$, viewed as a map onto
its closed range `LinearMap.range (periodizeCharCLM M γ hγ χ).toLinearMap` with the subspace
topology, is an open mapping. -/
theorem isOpenMap_rangeRestrict_periodizeCharCLM [MeasurableSpace M.kerMod] [BorelSpace M.kerMod]
    (γ : G) (hγ : 1 < nnrealUnitsToReal (M.mod γ)) (χ : G →ₜ* Circle) :
    IsOpenMap (periodizeCharCLM M γ hγ χ).rangeRestrict := by
  let R := LinearMap.range (periodizeCharCLM M γ hγ χ).toLinearMap
  let SinvR : R →L[ℂ] ExpSchwartzModulated M := (periodizeSectionCLM M γ hγ).comp R.subtypeL
  refine isOpenMap_of_rightInverse (periodizeCharCLM M γ hγ χ).rangeRestrict SinvR fun y ↦ ?_
  apply Subtype.ext
  have hy : y.1 ∈ isotypicQuotientSubmodule M γ χ := by
    rw [← range_periodizeCharCLM M γ hγ χ]; exact y.2
  change periodizeCLM M γ hγ (ExpSchwartzModulated.isotypicProjCLM M χ
    (periodizeSectionCLM M γ hγ y.1)) = y.1
  rw [ExpSchwartzModulated.isotypicProjCLM_eq_self_of_mem M χ
    (periodizeSectionCLM_mem_isotypic M γ hγ χ hy)]
  exact DFunLike.congr_fun (periodizeCLM_comp_periodizeSectionCLM M γ hγ) y.1

/-! ### Exact kernel characterization and Proposition 4.5.1.1 (4)–(6) -/

/-- $\Phi_\gamma \circ P_\gamma = 0$. -/
theorem periodizeCLM_comp_diffOpCLM_eq_zero (γ : G) (hγ : 1 < nnrealUnitsToReal (M.mod γ)) :
    (periodizeCLM M γ hγ).comp (ExpSchwartzModulated.diffOpCLM M γ) = 0 := by
  ext f q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  change (∑' k : ℤ, (f.toFun (γ ^ k * x) - f.toFun (γ * (γ ^ k * x)))) = 0
  have hsum1 := summable_zpow_mul M γ hγ f x
  have hsum2 : Summable fun k : ℤ ↦ f.toFun (γ * (γ ^ k * x)) := by
    have heq : (fun k : ℤ ↦ f.toFun (γ * (γ ^ k * x))) =
        fun k : ℤ ↦ f.toFun (γ ^ (k + 1) * x) := funext fun k ↦ by
      rw [zpow_add_one, mul_comm (γ ^ k) γ, mul_assoc]
    rw [heq]
    exact hsum1.comp_injective (Equiv.addRight (1 : ℤ)).injective
  rw [hsum1.tsum_sub hsum2]
  have hshift : (∑' k : ℤ, f.toFun (γ * (γ ^ k * x))) = ∑' k : ℤ, f.toFun (γ ^ k * x) := by
    have heq : (fun k : ℤ ↦ f.toFun (γ * (γ ^ k * x))) =
        fun k : ℤ ↦ f.toFun (γ ^ (k + 1) * x) := funext fun k ↦ by
      rw [zpow_add_one, mul_comm (γ ^ k) γ, mul_assoc]
    rw [heq]
    exact (Equiv.addRight (1 : ℤ)).tsum_eq fun k : ℤ ↦ f.toFun (γ ^ k * x)
  rw [hshift, sub_self]

/-- **Exact kernel–range identity**: $\mathrm{range}(P_\gamma) = \ker(\Phi_\gamma)$. -/
theorem range_diffOpCLM_eq_ker_periodizeCLM (γ : G) (hγ : 1 < nnrealUnitsToReal (M.mod γ)) :
    LinearMap.range (ExpSchwartzModulated.diffOpCLM M γ).toLinearMap =
      LinearMap.ker (periodizeCLM M γ hγ).toLinearMap := by
  ext f
  constructor
  · rintro ⟨φ, rfl⟩
    change periodizeCLM M γ hγ (ExpSchwartzModulated.diffOpCLM M γ φ) = 0
    exact DFunLike.congr_fun (periodizeCLM_comp_diffOpCLM_eq_zero M γ hγ) φ
  · intro hf
    have hf0 : periodizeCLM M γ hγ f = 0 := hf
    obtain ⟨L, F, hF⟩ := f.exists_factor'
    set T : ℝ := M.logMod γ
    have hT : 0 < T := by simpa [T, M.logMod_def] using Real.log_pos hγ
    set aL : Fin L.dim → ℝ := torusLift (L.proj (M.logSplitEquiv γ).1)
    let ΦF : ExpSchwartzTorusReal L.dim Unit := halfLineTelescopeFun aL hT F
    let φ : ExpSchwartzModulated M := ExpSchwartzModulated.stepMap M L ΦF
    refine ⟨φ, ExpSchwartzModulated.ext fun x ↦ ?_⟩
    change evalTorusReal ΦF (L.proj (M.logSplitEquiv x).1) (M.logMod x) -
      evalTorusReal ΦF (L.proj (M.logSplitEquiv (γ * x)).1) (M.logMod (γ * x)) = f.toFun x
    let z : Fin L.dim → ℝ := torusLift (L.proj (M.logSplitEquiv x).1)
    let u : ℝ := M.logMod x
    have hmkx : L.proj (M.logSplitEquiv x).1 =
        Multiplicative.ofAdd (fun i ↦ (z i : UnitAddCircle)) := (mk_torusLift _).symm
    have hmkγ : L.proj (M.logSplitEquiv γ).1 =
        Multiplicative.ofAdd (fun i ↦ (aL i : UnitAddCircle)) := (mk_torusLift _).symm
    have hmk_k : ∀ k : ℤ, L.proj (M.logSplitEquiv (γ ^ k * x)).1 =
        Multiplicative.ofAdd (fun i ↦ ((z + (k : ℝ) • aL) i : UnitAddCircle)) := fun k ↦ by
      have hfst : (M.logSplitEquiv (γ ^ k * x)).1 =
          ((M.logSplitEquiv γ).1) ^ k * (M.logSplitEquiv x).1 := by
        simp [M.logSplitEquiv_fst, map_mul, map_zpow]
      rw [hfst, map_mul, map_zpow, hmkγ, hmkx]
      apply Multiplicative.toAdd.injective
      ext i
      rw [toAdd_mul, toAdd_zpow, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd, Pi.add_apply, Pi.smul_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul,
        ← QuotientAddGroup.mk_add, add_comm]
    have hsum0 : ∑' k : ℤ, F.toFun (z + (k : ℝ) • aL) () (u + (k : ℝ) * T) = 0 := by
      have hval0 : (periodizeCLM M γ hγ f).toFun (ModulatedGroup.quotientZPowMk γ x) = 0 := by
        rw [hf0]; rfl
      rw [periodizeCLM_toFun] at hval0
      rw [← hval0]
      refine tsum_congr fun k ↦ ?_
      rw [hF (γ ^ k * x), hmk_k k, M.logMod_mul, M.logMod_zpow, add_comm ((k : ℝ) * T) u,
        evalTorusReal_mk]
    have hmk_γx : L.proj (M.logSplitEquiv (γ * x)).1 =
        Multiplicative.ofAdd (fun i ↦ ((z + aL) i : UnitAddCircle)) := by
      have h1 := hmk_k 1
      simpa only [zpow_one, Int.cast_one, one_smul] using h1
    have hlog_γx : M.logMod (γ * x) = u + T := by
      rw [M.logMod_mul, add_comm]
    rw [hF x, hmkx, hmk_γx, hlog_γx, evalTorusReal_mk, evalTorusReal_mk, evalTorusReal_mk]
    exact halfLineTelescopeFun_sub_shift.{0, 0, 0} aL hT F hsum0

/-- **Proposition 4.5.1.1 (6a)**: The difference operator $P_\gamma : \mathcal{S}_E(G) \to
\mathcal{S}_E(G)$ has closed range. -/
theorem isClosed_range_diffOpCLM (γ : G) (hγ : 1 < nnrealUnitsToReal (M.mod γ)) :
    IsClosed (LinearMap.range (ExpSchwartzModulated.diffOpCLM M γ).toLinearMap :
      Set (ExpSchwartzModulated M)) := by
  rw [range_diffOpCLM_eq_ker_periodizeCLM M γ hγ]
  have hker : (LinearMap.ker (periodizeCLM M γ hγ).toLinearMap : Set (ExpSchwartzModulated M)) =
      (periodizeCLM M γ hγ) ⁻¹' {0} := by
    ext f; simp
  rw [hker]
  exact isClosed_singleton.preimage (periodizeCLM M γ hγ).continuous

/-- **Proposition 4.5.1.1 (5)**: $\ker(\Phi_\gamma)$ is the closure in $\mathcal{S}_E(G)$ of the
linear subspace generated by $\phi(x) - \phi(\gamma x)$ as $\phi$ varies over
$\mathcal{S}_E(G)$. -/
theorem closure_range_diffOpCLM_eq_ker_periodizeCLM (γ : G)
    (hγ : 1 < nnrealUnitsToReal (M.mod γ)) :
    closure (LinearMap.range (ExpSchwartzModulated.diffOpCLM M γ).toLinearMap :
        Set (ExpSchwartzModulated M)) =
      (LinearMap.ker (periodizeCLM M γ hγ).toLinearMap : Set (ExpSchwartzModulated M)) := by
  rw [(isClosed_range_diffOpCLM M γ hγ).closure_eq, range_diffOpCLM_eq_ker_periodizeCLM M γ hγ]

/-- Exact isotypic kernel–range identity:
$P_\gamma(H^0(\chi|_{G_1}, \mathcal{S}_E(G))) = \ker(\Phi_{\chi,\gamma}) \cap
H^0(\chi|_{G_1}, \mathcal{S}_E(G))$. -/
theorem diffOp_isotypic_eq_ker_periodizeChar_inter_isotypic
    [MeasurableSpace M.kerMod] [BorelSpace M.kerMod]
    (γ : G) (hγ : 1 < nnrealUnitsToReal (M.mod γ)) (χ : G →ₜ* Circle) :
    Submodule.map (ExpSchwartzModulated.diffOpCLM M γ).toLinearMap
        (ExpSchwartzModulated.isotypicSubmodule M χ) =
      LinearMap.ker (periodizeCharCLM M γ hγ χ).toLinearMap ⊓
        ExpSchwartzModulated.isotypicSubmodule M χ := by
  ext f
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    have hmem : ExpSchwartzModulated.diffOpCLM M γ φ ∈
        ExpSchwartzModulated.isotypicSubmodule M χ := by
      have hcomm := DFunLike.congr_fun (ExpSchwartzModulated.isotypicProjCLM_comp_diffOpCLM M χ γ) φ
      have hself := ExpSchwartzModulated.isotypicProjCLM_eq_self_of_mem M χ hφ
      have heq : ExpSchwartzModulated.isotypicProjCLM M χ (ExpSchwartzModulated.diffOpCLM M γ φ) =
          ExpSchwartzModulated.diffOpCLM M γ φ := by
        simpa [ContinuousLinearMap.comp_apply, hself] using hcomm
      rw [← heq]
      exact ExpSchwartzModulated.isotypicProjCLM_mem M χ _
    refine ⟨?_, hmem⟩
    change periodizeCLM M γ hγ (ExpSchwartzModulated.isotypicProjCLM M χ
      (ExpSchwartzModulated.diffOpCLM M γ φ)) = 0
    rw [ExpSchwartzModulated.isotypicProjCLM_eq_self_of_mem M χ hmem]
    exact DFunLike.congr_fun (periodizeCLM_comp_diffOpCLM_eq_zero M γ hγ) φ
  · rintro ⟨hfker, hfiso⟩
    have hf0 : periodizeCLM M γ hγ f = 0 := by
      have h1 : periodizeCLM M γ hγ (ExpSchwartzModulated.isotypicProjCLM M χ f) = 0 := hfker
      rwa [ExpSchwartzModulated.isotypicProjCLM_eq_self_of_mem M χ hfiso] at h1
    have hmem_range : f ∈ LinearMap.range (ExpSchwartzModulated.diffOpCLM M γ).toLinearMap := by
      rw [range_diffOpCLM_eq_ker_periodizeCLM M γ hγ]; exact hf0
    obtain ⟨φ, rfl⟩ := hmem_range
    refine ⟨ExpSchwartzModulated.isotypicProjCLM M χ φ,
      ExpSchwartzModulated.isotypicProjCLM_mem M χ φ, ?_⟩
    have hcomm := DFunLike.congr_fun (ExpSchwartzModulated.isotypicProjCLM_comp_diffOpCLM M χ γ) φ
    have hself := ExpSchwartzModulated.isotypicProjCLM_eq_self_of_mem M χ hfiso
    exact hcomm.symm.trans hself

/-- **Proposition 4.5.1.1 (4)**: $\ker(\Phi_{\chi,\gamma}) \cap H^0(\chi|_{G_1}, \mathcal{S}_E(G))$
is the closure in $H^0(\chi|_{G_1}, \mathcal{S}_E(G))$ of the linear subspace generated by
$P_\gamma(\phi)$ as $\phi$ varies over $H^0(\chi|_{G_1}, \mathcal{S}_E(G))$. -/
theorem closure_diffOp_isotypic_eq_ker_periodizeChar_inter_isotypic
    [MeasurableSpace M.kerMod] [BorelSpace M.kerMod]
    (γ : G) (hγ : 1 < nnrealUnitsToReal (M.mod γ)) (χ : G →ₜ* Circle) :
    closure {f : ExpSchwartzModulated.isotypicSubmodule M χ |
        ∃ φ : ExpSchwartzModulated.isotypicSubmodule M χ,
          ExpSchwartzModulated.diffOpCLM M γ φ.1 = f.1} =
      {f : ExpSchwartzModulated.isotypicSubmodule M χ |
        f.1 ∈ LinearMap.ker (periodizeCharCLM M γ hγ χ).toLinearMap} := by
  have hset : {f : ExpSchwartzModulated.isotypicSubmodule M χ |
      ∃ φ : ExpSchwartzModulated.isotypicSubmodule M χ,
        ExpSchwartzModulated.diffOpCLM M γ φ.1 = f.1} =
      {f : ExpSchwartzModulated.isotypicSubmodule M χ |
        f.1 ∈ LinearMap.ker (periodizeCharCLM M γ hγ χ).toLinearMap} := by
    ext ⟨f, hf⟩
    simp only [Set.mem_ofPred_eq]
    have hiff := congrArg (fun S : Submodule ℂ (ExpSchwartzModulated M) ↦ f ∈ S)
      (diffOp_isotypic_eq_ker_periodizeChar_inter_isotypic M γ hγ χ)
    simp only [Submodule.mem_map, Submodule.mem_inf, ContinuousLinearMap.coe_coe] at hiff
    constructor
    · rintro ⟨⟨φ, hφ⟩, hEq⟩
      exact (hiff.mp ⟨φ, hφ, hEq⟩).1
    · intro hker
      obtain ⟨φ, hφ, hEq⟩ := hiff.mpr ⟨hker, hf⟩
      exact ⟨⟨φ, hφ⟩, hEq⟩
  rw [hset]
  have hclosed : IsClosed {f : ExpSchwartzModulated.isotypicSubmodule M χ |
      f.1 ∈ LinearMap.ker (periodizeCharCLM M γ hγ χ).toLinearMap} := by
    have hpre : {f : ExpSchwartzModulated.isotypicSubmodule M χ |
        f.1 ∈ LinearMap.ker (periodizeCharCLM M γ hγ χ).toLinearMap} =
        ((periodizeCharCLM M γ hγ χ).comp
          (ExpSchwartzModulated.isotypicSubmodule M χ).subtypeL) ⁻¹' {0} := by
      ext f; simp
    rw [hpre]
    exact isClosed_singleton.preimage
      ((periodizeCharCLM M γ hγ χ).comp
        (ExpSchwartzModulated.isotypicSubmodule M χ).subtypeL).continuous
  exact hclosed.closure_eq

end MonogenicPeriodization

/-! ### Köthe's Open Mapping Theorem (Remark 4.5.1.2) -/

section KotheOpenMapping

private lemma locallyConvexSpace_quotient_real {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [LocallyConvexSpace ℝ E]
    (N : Submodule ℝ E) : LocallyConvexSpace ℝ (E ⧸ N) := by
  refine LocallyConvexSpace.ofBasisZero ℝ (E ⧸ N) (N.mkQ '' ·) (fun s ↦ s ∈ 𝓝 0 ∧ Convex ℝ s)
    ⟨fun V ↦ ⟨fun hV ↦ ?_, fun ⟨U, ⟨hU, _⟩, hUV⟩ ↦
      mem_of_superset (by simpa using N.isOpenMap_mkQ.image_mem_nhds hU) hUV⟩⟩
    fun _ ⟨_, hsc⟩ ↦ hsc.linear_image N.mkQ
  obtain ⟨U, hU, hUV⟩ := (LocallyConvexSpace.convex_basis_zero ℝ E).mem_iff.mp
    (N.continuous_mkQ.continuousAt.preimage_mem_nhds (by simpa using hV))
  exact ⟨U, hU, image_subset_iff.mpr hUV⟩

/-- **Köthe's Open Mapping Theorem**: every continuous $\mathbb{R}$-linear surjection from a
De Wilde webbed locally convex space $E$ onto a Hausdorff locally convex inductive limit
$F = \varinjlim_i F_i$ of first-countable Baire spaces $F_i$ is an open map. -/
theorem kothe_openMapping_finalLocallyConvex
    {ι : Type*} {F_i : ι → Type*} {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [WebbedSpace ℝ E]
    [∀ i, AddCommGroup (F_i i)] [∀ i, Module ℝ (F_i i)] [∀ i, TopologicalSpace (F_i i)]
    [∀ i, IsTopologicalAddGroup (F_i i)] [∀ i, ContinuousSMul ℝ (F_i i)]
    [∀ i, FirstCountableTopology (F_i i)] [∀ i, BaireSpace (F_i i)]
    [AddCommGroup F] [Module ℝ F]
    (f : ∀ i, F_i i →ₗ[ℝ] F)
    (hT2 : @T2Space F (TauCeti.finalLocallyConvexTopology f))
    (S : E →ₗ[ℝ] F)
    (hS_cont : @Continuous E F inferInstance (TauCeti.finalLocallyConvexTopology f) S)
    (hS_surj : Function.Surjective S) :
    @IsOpenMap E F inferInstance (TauCeti.finalLocallyConvexTopology f) S := by
  let _ : TopologicalSpace F := TauCeti.finalLocallyConvexTopology f
  have _ : T2Space F := hT2
  let N : Submodule ℝ E := LinearMap.ker S
  have _ : LocallyConvexSpace ℝ (E ⧸ N) := locallyConvexSpace_quotient_real N
  have _ : WebbedSpace ℝ (E ⧸ N) :=
    WebbedSpace.of_continuous_surjective N.mkQ N.continuous_mkQ N.mkQ_surjective
  let e : (E ⧸ N) ≃ₗ[ℝ] F := LinearEquiv.ofBijective (N.liftQ S le_rfl)
    ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot N S le_rfl le_rfl),
     fun y ↦ let ⟨x, hx⟩ := hS_surj y; ⟨N.mkQ x, hx⟩⟩
  have he_cont : Continuous e := N.isQuotientMap_mkQ.continuous_iff.mpr hS_cont
  have hgraph_closed : IsClosed (e.symm.toLinearMap.graph : Set (F × (E ⧸ N))) := by
    have heq : (e.symm.toLinearMap.graph : Set (F × (E ⧸ N))) = {p | e p.2 = p.1} := by
      ext ⟨y, q⟩
      simp only [SetLike.mem_coe, LinearMap.mem_graph_iff, LinearEquiv.coe_coe, mem_ofPred_eq]
      exact ⟨fun h ↦ by rw [h, e.apply_symm_apply], fun h ↦ by rw [← h, e.symm_apply_apply]⟩
    exact heq ▸ isClosed_eq (he_cont.comp continuous_snd) continuous_fst
  have hsymm_cont : Continuous e.symm :=
    TauCeti.FinalLocallyConvexTopology.continuous_of_isClosed_graph_webbed f e.symm.toLinearMap
      hgraph_closed
  exact (Homeomorph.mk e.toEquiv he_cont hsymm_cont).isOpenMap.comp N.isOpenMap_mkQ

/-- Every Fréchet space `SmoothTorusFin d Q` is a Baire space (complete metrizable). -/
instance baireSpace_smoothTorusFin (d : ℕ) (Q : Type*) [Fintype Q] :
    BaireSpace (SmoothTorusFin d Q) := by
  have _ : (𝓤 (SmoothTorusFin d Q)).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero]
    infer_instance
  have _ : TopologicalSpace.IsCompletelyPseudoMetrizableSpace (SmoothTorusFin d Q) :=
    TopologicalSpace.IsCompletelyPseudoMetrizableSpace.of_completeSpace_pseudometrizable
  exact BaireSpace.of_completelyPseudoMetrizable

/-- Every Fréchet space `ExpSchwartzTorusReal d Q` is webbed over $\mathbb{R}$. -/
instance webbedSpace_real_expSchwartzTorusReal (d : ℕ) (Q : Type*) [Fintype Q] :
    WebbedSpace ℝ (ExpSchwartzTorusReal d Q) :=
  (IsFrechetSpace.of_withSeminorms (ExpSchwartzTorusReal.withSeminorms (d := d) (Q := Q)
    ℝ)).webbedSpace

/-- For a second-countable modulated group `G`, `ExpSchwartzModulated M` is webbed over
$\mathbb{R}$. -/
theorem webbedSpace_real_expSchwartzModulated {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G] (M : ModulatedGroup G) :
    WebbedSpace ℝ (ExpSchwartzModulated M) := by
  refine WebbedSpace.of_iUnion_range_eq_univ
    (fun N : ℕ ↦ (ExpSchwartzModulated.stepCLM M
      (SchwartzBruhatCompact.enumTorusHom M.kerMod N)).restrictScalars ℝ) ?_
  ext f
  refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
  obtain ⟨L, F, hF⟩ := f.exists_factor'
  obtain ⟨N, idx, hfac⟩ := ExpSchwartzModulated.exists_factor_enumTorusHom M L
  refine Set.mem_iUnion.mpr ⟨N, ExpSchwartzTorusReal.pullbackShearCLM (finIndexProjCLM idx)
    (finIndexProjCLM_maps_int idx) 0 0 id 0 F, ?_⟩
  have h1 := congrArg (fun φ ↦ φ F) hfac
  ext x
  exact (congrArg (fun g : ExpSchwartzModulated M ↦ g.toFun x) h1.symm).trans (hF x).symm

/-- **Remark 4.5.1.2 (Köthe Open Mapping instantiation)**: every continuous $\mathbb{C}$-linear
surjection from $\mathcal{S}_E(G)$ onto $\mathcal{S}(K)$ (for second-countable modulated $G$ and
commutative topological group $K$) is an open mapping. -/
theorem isOpenMap_of_surjective_expSchwartzModulated_to_schwartzBruhat
    {G K : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [SecondCountableTopology G] (M : ModulatedGroup G)
    [CommGroup K] [TopologicalSpace K]
    (S : ExpSchwartzModulated M →L[ℂ] SchwartzBruhatCompact K) (hS : Function.Surjective S) :
    IsOpenMap S := by
  have _ : WebbedSpace ℝ (ExpSchwartzModulated M) := webbedSpace_real_expSchwartzModulated M
  exact kothe_openMapping_finalLocallyConvex
    (fun L : TorusHom K ↦ (SchwartzBruhatCompact.stepMap L).restrictScalars ℝ)
    inferInstance (S.toLinearMap.restrictScalars ℝ) S.continuous hS

end KotheOpenMapping

end PeriodicSchauder
