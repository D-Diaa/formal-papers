module

public import PaperLib.NumberTheory.ModularityLifting.IharaCongruenceLemma.Summary
public import PaperLib.NumberTheory.ModularityLifting.RibetLatticeExtension.DvrLattice
public import PaperLib.NumberTheory.ModularityLifting.RibetLatticeExtension.BlockExtension
public import PaperLib.NumberTheory.ModularityLifting.RibetLatticeExtension.ResidualExtension
public import PaperLib.NumberTheory.ModularityLifting.RibetLatticeExtension.RibetSharpness
public import PaperLib.NumberTheory.ModularityLifting.RibetLatticeExtension.GmaAlgebra
public import PaperLib.NumberTheory.ModularityLifting.RibetLatticeExtension.ReducibilityIdeal
public import PaperLib.NumberTheory.ModularityLifting.RibetLatticeExtension.FractionalGmaBridge
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Ribet's Lattice Extension Synthesis, Generalized Matrix Algebras, and Group Cohomology

Under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), this headline synthesis
module unifies the six foundational leaf modules of Ribet's lattice-extension method together with
`FractionalGmaBridge` into an end-to-end theory connecting DVR lattice geometry, representation
cohomology (`groupCohomology.H1`), and Bellaïche–Chenevier generalized matrix algebras (GMAs):

1. **Generic-Fiber Lattice Embeddings and Bundled Rank-$n$ Ribet Synthesis**:
   We construct the generic-fiber coordinate embedding `piAlgebraMap` and standard integral lattice
   `stdIntGStableLattice`, prove that every full DVR lattice in $K^n$ admits a free `Fin n`-basis
   (`nonempty_basis_fin_of_isFullDvrLattice`), and establish `ribet_gStableDvrLattice_extension`
   composing `DvrLattice.GStableDvrLattice` with `ribet_nonsplit_lattice_extension`.
2. **End-to-End Complete-DVR Dual Lattice and `groupCohomology.H1` Master Theorems**:
   Over an adically complete DVR $R$ with fraction field $K$ and residue field $k$, if
   $\rho : G \to \mathrm{GL}_2(K)$ is $K$-irreducible and admits a $G$-stable full $R$-lattice $L_0$
   whose mod-$\varpi$ reduction splits into constituents $\chi_1, \chi_2 : G \to k^\times$, we prove
   (`ribet_complete_dvr_dual_h1_synthesis`) that **both** Mathlib cohomology spaces
   `groupCohomology.H1 (charTwistRep χ₁ χ₂)` and `groupCohomology.H1 (charTwistRep χ₂ χ₁)` are
   nontrivial and realized by full free rank-$2$ $G$-stable DVR lattices $L_{12}, L_{21} \subseteq
   K^2$ with non-semisimple reductions in opposite directions, plus exact order-$p$ residual
   unipotent commutators (`ribet_complete_dvr_dual_commutator_order_char`).
3. **Unified Ribet, Fractional GMA, and `groupCohomology.H1` Master Synthesis**:
   Composing `FractionalGmaBridge` (`fractionalGmaPairing`, `fractionalGmaToMatrix`,
   `exists_primitive_rescale_fractionalGma`, `gmaDualToGroupH1_injective`,
   `gma_multiplicity_one_cyclic_offDiag`) with `ribet_complete_dvr_dual_h1_synthesis`, we prove
   `ribet_fractionalGma_unified_h1_synthesis` linking GMA reducibility ideals, primitive DVR
   rescaling, cyclic off-diagonal multiplicity-one structure, and dual `H¹` lattice realizations.
4. **Joint $5$-adic and $2$-adic Witnesses and Unified Three-Hypothesis Sharpness**:
   We instantiate the Ribet + fractional GMA + `groupCohomology.H1` synthesis unconditionally over
   $\mathbb{Z}_5$ (`padicFive_ribet_dual_h1_witness`, `padicFive_complete_dvr_synthesis_witness`,
   `padicFive_commutator_order_five_witness`, `padicFive_fractionalGma_h1_witness`) and
   $\mathbb{Z}_2$ (`padicTwo_stdIntGStableLattice_witness`), and prove
   `ribet_gma_threefold_sharpness_summary` packaging all three sharpness counterexamples (generic
   reducibility over $\mathbb{Q}_5$, incompleteness of $\mathbb{Z}_{(5)}$, and $3$-block Heisenberg
   cross-multiplication).
5. **End-to-End Ihara–Wiles–Ribet Congruence and Level-Lowering Synthesis**:
   Importing `IharaCongruenceLemma`, we prove `ihara_ribet_complete_dvr_level_lowering_synthesis`
   unifying coprime level-$N$ Hecke-localized Ihara `H¹` injectivity, DVR `ϖ`-saturation, Wiles's
   Gorenstein `η`-ideal divisibility `ϖ ∣ p_R(t_π)`, and Ribet's dual non-semisimple lattice
   extensions in `groupCohomology.H1`, accompanied by the unconditional `p`-adic witness
   `ihara_ribet_padic_joint_witness`.

## References

* K. A. Ribet (1976), *A modular construction of unramified $p$-extensions of
  $\mathbb{Q}(\mu_p)$*, Invent. Math. 34, 151–162 (Proposition 2.1).
* K. A. Ribet (1990), *On modular representations of
  $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ arising from modular forms*, Invent. Math. 100,
  431–476.
* J. Bellaïche and G. Chenevier (2009), *Families of Galois representations and Selmer groups*,
  Astérisque 324, Chapter 1 (§1.3, §1.5, Proposition 1.5.1, Theorem 1.5.5, Proposition 1.5.6).

## Main declarations

* `ModularityLifting.RibetLattice.ribet_gStableDvrLattice_extension`,
  `ModularityLifting.RibetLattice.ribet_complete_dvr_dual_h1_synthesis`: bundled complete-DVR
  dual lattice and `groupCohomology.H1` realizations of Ribet's theorem.
* `ModularityLifting.RibetLattice.ribet_fractionalGma_unified_h1_synthesis`: unified Ribet,
  fractional GMA reducibility-ideal, and `groupCohomology.H1` synthesis.
* `ModularityLifting.RibetLattice.ihara_ribet_complete_dvr_level_lowering_synthesis`,
  `ModularityLifting.RibetLattice.ihara_ribet_padic_joint_witness`: end-to-end Ihara–Wiles–Ribet
  level-lowering synthesis and unconditional `p`-adic witness.
-/

@[expose] public section

open scoped Pointwise DualNumber
open ModularityLifting.RibetLattice.DvrLattice
open ModularityLifting.RibetLattice.BlockExtension
open ModularityLifting.RibetLattice.ResidualExtension
open ModularityLifting.RibetLattice.RibetSharpness
open ModularityLifting.RibetLattice.GmaAlgebra
open ModularityLifting.RibetLattice.ReducibilityIdeal
open ModularityLifting.RibetLattice.FractionalGmaBridge

namespace ModularityLifting.RibetLattice

/-! ### 1. Generic-Fiber Lattice Embeddings and Bundled Rank-$n$ Ribet Synthesis -/

section GenericFiberAndBundledRibet

/-- Coordinatewise $R$-linear embedding `(Fin n → R) →ₗ[R] (Fin n → K)` into the generic fiber. -/
def piAlgebraMap (R K : Type*) [CommRing R] [Field K] [Algebra R K] (n : ℕ) :
    (Fin n → R) →ₗ[R] (Fin n → K) where
  toFun x i := algebraMap R K (x i)
  map_add' x y := funext fun i => map_add (algebraMap R K) (x i) (y i)
  map_smul' r x := funext fun i => by simp [Algebra.smul_def]

@[simp]
theorem piAlgebraMap_apply {R K : Type*} [CommRing R] [Field K] [Algebra R K] {n : ℕ}
    (x : Fin n → R) (i : Fin n) :
    piAlgebraMap R K n x i = algebraMap R K (x i) := rfl

/-- Injectivity of `piAlgebraMap R K n` when $K$ is the fraction field of $R$. -/
theorem piAlgebraMap_injective (R K : Type*) [CommRing R] [Field K] [Algebra R K]
    [IsFractionRing R K] (n : ℕ) :
    Function.Injective (piAlgebraMap R K n) := fun _ _ h =>
  funext fun i => IsFractionRing.injective R K (congrFun h i)

/-- The image of `piAlgebraMap R K n` equals `DvrLattice.stdLattice R K n`. -/
theorem range_piAlgebraMap_eq_stdLattice (R K : Type*) [CommRing R] [Field K] [Algebra R K]
    (n : ℕ) :
    LinearMap.range (piAlgebraMap R K n) = stdLattice R K n := by
  ext v
  rw [LinearMap.mem_range, mem_stdLattice_iff]
  refine ⟨fun ⟨x, hx⟩ i => ⟨x i, congrFun hx i⟩, fun hv => ?_⟩
  choose x hx using hv
  exact ⟨x, funext hx⟩

/-- Standard `GStableDvrLattice` on `stdLattice R K n` attached to `ρ_int : G →* GL_n(R)`. -/
def stdIntGStableLattice (R K : Type*) [CommRing R] [Field K] [Algebra R K]
    {G : Type*} [Group G] {n : ℕ} (ρ_int : G →* Matrix.GeneralLinearGroup (Fin n) R) :
    GStableDvrLattice R K (matGLToLinRep ((mapGLHom (algebraMap R K)).comp ρ_int)) where
  carrier := stdLattice R K n
  isFull := isFullDvrLattice_stdLattice R K n
  stable g v hv := by
    rw [← range_piAlgebraMap_eq_stdLattice] at hv ⊢
    rcases hv with ⟨x, rfl⟩
    refine ⟨matGLToLinRep ρ_int g x, ?_⟩
    ext i
    simp [matGLToLinRep_apply, coe_mapGLHom_apply, Matrix.mulVec, dotProduct, map_mul]

@[simp]
theorem carrier_stdIntGStableLattice (R K : Type*) [CommRing R] [Field K] [Algebra R K]
    {G : Type*} [Group G] {n : ℕ} (ρ_int : G →* Matrix.GeneralLinearGroup (Fin n) R) :
    (stdIntGStableLattice R K ρ_int).carrier = stdLattice R K n := rfl

/-- Over a DVR $R$ with fraction field $K$, every full $R$-lattice $L \subseteq K^n$ admits a free
$R$-basis indexed by `Fin n`. -/
theorem nonempty_basis_fin_of_isFullDvrLattice {R K : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {n : ℕ} {ϖ : R} (hϖ : Irreducible ϖ) {L : Submodule R (Fin n → K)}
    (hL : IsFullDvrLattice K L) :
    Nonempty (Module.Basis (Fin n) R ↥L) := by
  obtain ⟨m₁, hm₁⟩ := hL.exists_pow_smul_le hϖ (isFullDvrLattice_stdLattice R K n)
  obtain ⟨m₂, hm₂⟩ :=
    (isFullDvrLattice_stdLattice R K n).exists_pow_smul_le hϖ (hL.pow_uniformizer_smul hϖ m₁)
  let L_R : Submodule R (Fin n → R) := ((ϖ ^ m₁) • L).comap (piAlgebraMap R K n)
  have hpow_LR : (ϖ ^ m₂) • (⊤ : Submodule R (Fin n → R)) ≤ L_R := by
    rintro _ ⟨x, -, rfl⟩
    change piAlgebraMap R K n ((ϖ ^ m₂) • x) ∈ (ϖ ^ m₁) • L
    rw [map_smul]
    refine hm₂ (Submodule.smul_mem_pointwise_smul (piAlgebraMap R K n x) (ϖ ^ m₂) _ ?_)
    rw [← range_piAlgebraMap_eq_stdLattice]
    exact ⟨x, rfl⟩
  obtain ⟨b_R⟩ := nonempty_basis_fin_of_pow_smul_top_le hϖ.ne_zero hpow_LR
  have hmap_eq : L_R.map (piAlgebraMap R K n) = (ϖ ^ m₁) • L := by
    refine le_antisymm (Submodule.map_comap_le _ _) (fun v hv => ?_)
    have hv_std : v ∈ LinearMap.range (piAlgebraMap R K n) :=
      (range_piAlgebraMap_eq_stdLattice R K n).symm ▸ hm₁ hv
    rcases hv_std with ⟨x, rfl⟩
    exact ⟨x, hv, rfl⟩
  let e_map : ↥L_R ≃ₗ[R] ↥((ϖ ^ m₁) • L) :=
    (L_R.equivMapOfInjective (piAlgebraMap R K n) (piAlgebraMap_injective R K n)).trans
      (LinearEquiv.ofEq _ _ hmap_eq)
  let u : Kˣ := uniformizerUnit K hϖ ^ m₁
  have hu_smul : ∀ x : Fin n → K, (ϖ ^ m₁) • x = u • x := fun x => by
    dsimp only [u]
    rw [Units.smul_def, Units.val_pow_eq_pow_val, coe_uniformizerUnit, ← map_pow, algebraMap_smul]
  let e_scale : ↥L ≃ₗ[R] ↥((ϖ ^ m₁) • L) :=
    { toFun := fun x => ⟨(ϖ ^ m₁) • x.1, Submodule.smul_mem_pointwise_smul x.1 (ϖ ^ m₁) L x.2⟩
      map_add' := fun x y => Subtype.ext (smul_add (ϖ ^ m₁) x.1 y.1)
      map_smul' := fun r x => Subtype.ext (smul_comm (ϖ ^ m₁) r x.1)
      invFun := fun y => ⟨u⁻¹ • y.1, by
        rcases (Submodule.mem_smul_pointwise_iff_exists y.1 (ϖ ^ m₁) L).mp y.2 with ⟨x, hx, hEq⟩
        rw [← hEq, hu_smul, inv_smul_smul]
        exact hx⟩
      left_inv := fun x => Subtype.ext (by
        dsimp only
        rw [hu_smul, inv_smul_smul])
      right_inv := fun y => Subtype.ext (by
        dsimp only
        rw [hu_smul, smul_inv_smul]) }
  exact ⟨b_R.map (e_map.trans e_scale.symm)⟩

private noncomputable def intGLOfBasis {R K G : Type*} [CommRing R] [Field K] [Algebra R K]
    [Group G] {n : ℕ} {ρ : G →* Matrix.GeneralLinearGroup (Fin n) K}
    {L₀ : GStableDvrLattice R K (matGLToLinRep ρ)}
    (b₀ : Module.Basis (Fin n) R ↥L₀.carrier) :
    G →* Matrix.GeneralLinearGroup (Fin n) R :=
  have hres_one : L₀.restrict 1 = LinearMap.id :=
    LinearMap.ext fun x => Subtype.ext (by
      change (matGLToLinRep ρ 1 x.1 : Fin n → K) = x.1
      rw [map_one]
      rfl)
  have hres_mul : ∀ g h : G, L₀.restrict (g * h) = (L₀.restrict g).comp (L₀.restrict h) :=
    fun g h => LinearMap.ext fun x => Subtype.ext (by
      change (matGLToLinRep ρ (g * h) x.1 : Fin n → K) =
        matGLToLinRep ρ g (matGLToLinRep ρ h x.1)
      rw [map_mul]
      rfl)
  { toFun := fun g =>
      { val := LinearMap.toMatrix b₀ b₀ (L₀.restrict g)
        inv := LinearMap.toMatrix b₀ b₀ (L₀.restrict g⁻¹)
        val_inv := by
          rw [← LinearMap.toMatrix_comp, ← hres_mul, mul_inv_cancel, hres_one,
            LinearMap.toMatrix_id b₀]
        inv_val := by
          rw [← LinearMap.toMatrix_comp, ← hres_mul, inv_mul_cancel, hres_one,
            LinearMap.toMatrix_id b₀] }
    map_one' := Units.ext (by
      change LinearMap.toMatrix b₀ b₀ (L₀.restrict 1) = 1
      rw [hres_one, LinearMap.toMatrix_id b₀])
    map_mul' := fun g h => Units.ext (by
      change LinearMap.toMatrix b₀ b₀ (L₀.restrict (g * h)) =
        LinearMap.toMatrix b₀ b₀ (L₀.restrict g) * LinearMap.toMatrix b₀ b₀ (L₀.restrict h)
      rw [hres_mul, LinearMap.toMatrix_comp b₀ b₀ b₀]) }

private noncomputable def basisKEquiv {R K G : Type*} [CommRing R] [Field K] [Algebra R K]
    [Group G] {n : ℕ} {ρ : G →* Matrix.GeneralLinearGroup (Fin n) K}
    {L₀ : GStableDvrLattice R K (matGLToLinRep ρ)}
    (b₀ : Module.Basis (Fin n) R ↥L₀.carrier) :
    (Fin n → K) ≃ₗ[K] (Fin n → K) :=
  let E_lin : (Fin n → K) →ₗ[K] (Fin n → K) :=
    { toFun := fun w => ∑ j : Fin n, w j • (b₀ j : Fin n → K)
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c w => by simp [Finset.smul_sum, mul_smul] }
  have hE_surj : Function.Surjective E_lin := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← L₀.isFull.span_eq_top, Submodule.span_le]
    intro v hv
    refine ⟨fun j => algebraMap R K (b₀.repr ⟨v, hv⟩ j), ?_⟩
    change (∑ j : Fin n, algebraMap R K (b₀.repr ⟨v, hv⟩ j) • (b₀ j : Fin n → K)) = v
    simp only [algebraMap_smul]
    have hsum := congrArg Subtype.val (b₀.sum_repr ⟨v, hv⟩)
    rwa [Submodule.coe_sum] at hsum
  have hE_inj : Function.Injective E_lin :=
    LinearMap.ker_eq_bot.mp
      ((LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank rfl).mpr
        (LinearMap.range_eq_top.mpr hE_surj))
  LinearEquiv.ofBijective E_lin ⟨hE_inj, hE_surj⟩

private theorem basisKEquiv_intertwine {R K G : Type*} [CommRing R] [Field K] [Algebra R K]
    [Group G] {n : ℕ} {ρ : G →* Matrix.GeneralLinearGroup (Fin n) K}
    {L₀ : GStableDvrLattice R K (matGLToLinRep ρ)}
    (b₀ : Module.Basis (Fin n) R ↥L₀.carrier) (g : G) (w : Fin n → K) :
    matGLToLinRep ρ g (basisKEquiv b₀ w) =
      basisKEquiv b₀ (matGLToLinRep ((mapGLHom (algebraMap R K)).comp (intGLOfBasis b₀)) g w) := by
  have hsingle : ∀ j : Fin n,
      matGLToLinRep ρ g (b₀ j : Fin n → K) =
        basisKEquiv b₀
          (matGLToLinRep ((mapGLHom (algebraMap R K)).comp (intGLOfBasis b₀)) g
            (Pi.single j 1)) := fun j => by
    have hrepr := congrArg Subtype.val (b₀.sum_repr (L₀.restrict g (b₀ j)))
    rw [Submodule.coe_sum] at hrepr
    change ((L₀.restrict g (b₀ j) : ↥L₀.carrier) : Fin n → K) = _
    rw [← hrepr]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcol : (((algebraMap R K).mapMatrix
        (LinearMap.toMatrix b₀ b₀ (L₀.restrict g))).mulVec (Pi.single j (1 : K))) i =
        algebraMap R K (b₀.repr (L₀.restrict g (b₀ j)) i) := by
      simp [Matrix.mulVec_single, LinearMap.toMatrix_apply]
    change (b₀.repr (L₀.restrict g (b₀ j)) i) • (b₀ i : Fin n → K) =
      ((((algebraMap R K).mapMatrix (LinearMap.toMatrix b₀ b₀ (L₀.restrict g))).mulVec
        (Pi.single j (1 : K))) i) • (b₀ i : Fin n → K)
    rw [hcol, algebraMap_smul]
  change matGLToLinRep ρ g (∑ j : Fin n, w j • (b₀ j : Fin n → K)) = _
  rw [map_sum]
  have hw_sum : w = ∑ j : Fin n, w j • Pi.single j (1 : K) := by
    ext i
    simp [Pi.single_apply]
  conv_rhs => rw [hw_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.map_smul, LinearMap.map_smul, LinearEquiv.map_smul, hsingle j]

private noncomputable def embedIntSublattice {R K G : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] [Group G]
    {n : ℕ} {ϖ : R} (hϖ : Irreducible ϖ)
    {ρ : G →* Matrix.GeneralLinearGroup (Fin n) K}
    {ρ_int : G →* Matrix.GeneralLinearGroup (Fin n) R}
    (L₀ : GStableDvrLattice R K (matGLToLinRep ρ))
    (E_R : (Fin n → R) →ₗ[R] (Fin n → K)) (hER_inj : Function.Injective E_R)
    (hER_eq : ∀ g : G, ∀ x : Fin n → R,
      matGLToLinRep ρ g (E_R x) = E_R (matGLToLinRep ρ_int g x))
    (htop_map : (⊤ : Submodule R (Fin n → R)).map E_R = L₀.carrier)
    {L' : Submodule R (Fin n → R)} {m : ℕ}
    (hL' : IsGStable (matGLToLinRep ρ_int) L')
    (hpow : (ϖ ^ m) • (⊤ : Submodule R (Fin n → R)) ≤ L') :
    GStableDvrLattice R K (matGLToLinRep ρ) where
  carrier := L'.map E_R
  isFull := by
    refine IsFullDvrLattice.of_le_of_le (L₀.isFull.pow_uniformizer_smul hϖ m) L₀.isFull.fg ?_ ?_
    · rw [← htop_map]
      rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
      exact ⟨(ϖ ^ m) • x, hpow (Submodule.smul_mem_pointwise_smul x (ϖ ^ m) ⊤ trivial),
        map_smul E_R (ϖ ^ m) x⟩
    · rw [← htop_map]
      exact Submodule.map_mono le_top
  stable g _ := by
    rintro ⟨x, hx, rfl⟩
    let _ := hER_inj
    exact ⟨matGLToLinRep ρ_int g x, isGStable_iff.mp hL' g x hx, (hER_eq g x).symm⟩

@[simp]
private theorem carrier_embedIntSublattice {R K G : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] [Group G]
    {n : ℕ} {ϖ : R} (hϖ : Irreducible ϖ)
    {ρ : G →* Matrix.GeneralLinearGroup (Fin n) K}
    {ρ_int : G →* Matrix.GeneralLinearGroup (Fin n) R}
    (L₀ : GStableDvrLattice R K (matGLToLinRep ρ))
    (E_R : (Fin n → R) →ₗ[R] (Fin n → K)) (hER_inj : Function.Injective E_R)
    (hER_eq : ∀ g : G, ∀ x : Fin n → R,
      matGLToLinRep ρ g (E_R x) = E_R (matGLToLinRep ρ_int g x))
    (htop_map : (⊤ : Submodule R (Fin n → R)).map E_R = L₀.carrier)
    {L' : Submodule R (Fin n → R)} {m : ℕ}
    (hL' : IsGStable (matGLToLinRep ρ_int) L')
    (hpow : (ϖ ^ m) • (⊤ : Submodule R (Fin n → R)) ≤ L') :
    (embedIntSublattice hϖ L₀ E_R hER_inj hER_eq htop_map hL' hpow).carrier = L'.map E_R := rfl

private noncomputable def modQuotMapEquiv {R V₁ V₂ : Type*} [CommRing R]
    [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
    (f : V₁ →ₗ[R] V₂) (hf : Function.Injective f) (L : Submodule R V₁) (ϖ : R) :
    (↥L ⧸ (ϖ • (⊤ : Submodule R ↥L))) ≃ₗ[R]
      (↥(L.map f) ⧸ (ϖ • (⊤ : Submodule R ↥(L.map f)))) :=
  let e₀ : ↥L ≃ₗ[R] ↥(L.map f) := L.equivMapOfInjective f hf
  Submodule.Quotient.equiv (ϖ • (⊤ : Submodule R ↥L)) (ϖ • (⊤ : Submodule R ↥(L.map f))) e₀ (by
    ext y
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, Submodule.mem_smul_pointwise_iff_exists]
    constructor
    · rintro ⟨_, ⟨x, -, rfl⟩, rfl⟩
      exact ⟨e₀ x, trivial, (e₀.map_smul ϖ x).symm⟩
    · rintro ⟨z, -, rfl⟩
      refine ⟨ϖ • e₀.symm z, ⟨e₀.symm z, trivial, rfl⟩, ?_⟩
      rw [e₀.map_smul, e₀.apply_symm_apply])

/-- **Bundled `GStableDvrLattice` Form of Ribet's Non-Semisimple Lattice Theorem**:
Composing `DvrLattice.GStableDvrLattice` with `ResidualExtension.ribet_nonsplit_lattice_extension`,
any $K$-irreducible $\rho_{\mathrm{int}} : G \to \mathrm{GL}_n(R)$ over an adically complete DVR
$R$ whose mod-$\varpi$ quotient admits a proper nonzero $G$-stable submodule $W_1$ possesses a full
free rank-$n$ `GStableDvrLattice` in $K^n$ realizing a nonzero reversed class in `ExtOneSpace`. -/
theorem ribet_gStableDvrLattice_extension {R K G : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Group G] {n : ℕ} {ϖ : R} (hϖ : Irreducible ϖ)
    (ρ_int : G →* Matrix.GeneralLinearGroup (Fin n) R)
    (hirr : IsIrreducibleRep (matGLToLinRep ((mapGLHom (algebraMap R K)).comp ρ_int)))
    (W₁ : Submodule R ((Fin n → R) ⧸ (ϖ • (⊤ : Submodule R (Fin n → R)))))
    (hW₁_st : IsGStable (modUniformizerRep ϖ (matGLToLinRep ρ_int)) W₁)
    (hW₁_bot : ⊥ < W₁) (hW₁_top : W₁ < ⊤) :
    let ρK := (mapGLHom (algebraMap R K)).comp ρ_int
    let ρW₁ := subrepOfStable (modUniformizerRep ϖ (matGLToLinRep ρ_int)) W₁ hW₁_st
    let ρW₂ := quotRepOfStable (modUniformizerRep ϖ (matGLToLinRep ρ_int)) W₁ hW₁_st
    ∃ (L_K : GStableDvrLattice R K (matGLToLinRep ρK))
      (c : ExtCocycle R G ρW₂ ρW₁),
      Nonempty (Module.Basis (Fin n) R ↥L_K.carrier) ∧
      extOneClass c ≠ 0 ∧
      ∃ Ψ : (↥L_K.carrier ⧸ (ϖ • (⊤ : Submodule R ↥L_K.carrier))) ≃ₗ[R]
          ((((Fin n → R) ⧸ (ϖ • (⊤ : Submodule R (Fin n → R)))) ⧸ W₁) × ↥W₁),
        ∀ g : G, ∀ q, Ψ (L_K.residualEnd ϖ g q) = blockExtRep c g (Ψ q) := by
  intro ρK ρW₁ ρW₂
  have hcompat : ∀ g : G, ∀ x : Fin n → R,
      matGLToLinRep ρK g (fun i => algebraMap R K (x i)) =
        fun i => algebraMap R K (matGLToLinRep ρ_int g x i) := fun g x => by
    ext i
    simp [ρK, matGLToLinRep_apply, coe_mapGLHom_apply, Matrix.mulVec, dotProduct, map_mul]
  obtain ⟨L', m, hL', _, _, hpow, ⟨b_L'⟩, _, _, c, hc_ne, Φ, hΦ⟩ :=
    ribet_nonsplit_lattice_extension hϖ (matGLToLinRep ρ_int) (matGLToLinRep ρK)
      hcompat hirr W₁ hW₁_st hW₁_bot hW₁_top
  let L₀ := stdIntGStableLattice R K ρ_int
  have htop_map : (⊤ : Submodule R (Fin n → R)).map (piAlgebraMap R K n) = L₀.carrier := by
    rw [Submodule.map_top, range_piAlgebraMap_eq_stdLattice]
    rfl
  have hER_eq : ∀ g : G, ∀ x : Fin n → R,
      matGLToLinRep ρK g (piAlgebraMap R K n x) =
        piAlgebraMap R K n (matGLToLinRep ρ_int g x) := hcompat
  let L_K := embedIntSublattice hϖ L₀ (piAlgebraMap R K n) (piAlgebraMap_injective R K n)
    hER_eq htop_map hL' hpow
  let eQ := modQuotMapEquiv (piAlgebraMap R K n) (piAlgebraMap_injective R K n) L' ϖ
  refine ⟨L_K, c, ⟨b_L'.map (L'.equivMapOfInjective _ (piAlgebraMap_injective R K n))⟩, hc_ne,
    eQ.symm.trans Φ, fun g q => ?_⟩
  obtain ⟨⟨_, ⟨x, hx, rfl⟩⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  let mkK (y : Fin n → R) (hy : y ∈ L') :
      ↥L_K.carrier ⧸ (ϖ • (⊤ : Submodule R ↥L_K.carrier)) :=
    Submodule.Quotient.mk (p := ϖ • (⊤ : Submodule R ↥L_K.carrier))
      ⟨piAlgebraMap R K n y, ⟨y, hy, rfl⟩⟩
  have hsymm : ∀ (y : Fin n → R) (hy : y ∈ L'),
      eQ.symm (mkK y hy) = Submodule.Quotient.mk ⟨y, hy⟩ := fun y hy =>
    eQ.injective (eQ.apply_symm_apply _)
  have hact : L_K.residualEnd ϖ g (mkK x hx) =
      mkK (matGLToLinRep ρ_int g x) (isGStable_iff.mp hL' g x hx) := by
    dsimp only [mkK]
    rw [GStableDvrLattice.residualEnd_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (hER_eq g x))
  change Φ (eQ.symm (L_K.residualEnd ϖ g (mkK x hx))) =
    blockExtRep c g (Φ (eQ.symm (mkK x hx)))
  rw [hact, hsymm, hsymm]
  exact hΦ g (Submodule.Quotient.mk ⟨x, hx⟩)

private def transportCharExtCocycle {k₁ k₂ G : Type*} [CommRing k₁] [CommRing k₂] [Group G]
    (e : k₁ ≃+* k₂) {χ₁ χ₂ : G →* k₁ˣ}
    (c : CharExtCocycle k₂ G ((Units.map e.toMonoidHom).comp χ₁)
      ((Units.map e.toMonoidHom).comp χ₂)) :
    CharExtCocycle k₁ G χ₁ χ₂ :=
  ⟨fun g => e.symm (c.1 g), fun g h => by
    apply e.injective
    rw [map_add, map_mul, map_mul, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
    exact c.2 g h⟩

private theorem charExtOneClass_transport_ne_zero {k₁ k₂ G : Type*} [CommRing k₁] [CommRing k₂]
    [Group G] (e : k₁ ≃+* k₂) {χ₁ χ₂ : G →* k₁ˣ}
    {c : CharExtCocycle k₂ G ((Units.map e.toMonoidHom).comp χ₁)
      ((Units.map e.toMonoidHom).comp χ₂)}
    (hc : charExtOneClass c ≠ 0) :
    charExtOneClass (transportCharExtCocycle e c) ≠ 0 := by
  intro h0
  rw [charExtOneClass_eq_zero_iff, mem_charExtCoboundary_iff] at h0
  rcases h0 with ⟨a, ha⟩
  apply hc
  rw [charExtOneClass_eq_zero_iff, mem_charExtCoboundary_iff]
  refine ⟨e a, Subtype.ext (funext fun g => ?_)⟩
  have hag := congrArg e (congrFun (congrArg Subtype.val ha) g)
  change e (a * ((χ₂ g : k₁) - (χ₁ g : k₁))) = e (e.symm (c.1 g)) at hag
  rw [map_mul, map_sub, e.apply_symm_apply] at hag
  exact hag

end GenericFiberAndBundledRibet

/-! ### 2. End-to-End Complete-DVR Dual Lattice and `groupCohomology.H1` Master Theorems -/

section CompleteDvrDualH1Master

universe u
variable {R K G : Type u} [CommRing R] [IsDomain R]
  [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [Field K] [Algebra R K] [IsFractionRing R K] [Group G]

/-- **End-to-End Complete-DVR Dual Lattice and `groupCohomology.H1` Master Theorem**
(`ribet_complete_dvr_dual_h1_synthesis`):
Let $R$ be an adically complete DVR with uniformizer $\varpi$, fraction field $K$, and residue
field $k$. If $\rho : G \to \mathrm{GL}_2(K)$ is irreducible over $K$ and admits a $G$-stable full
$R$-lattice $L_0 \subseteq K^2$ whose mod-$\varpi$ reduction splits into constituents
$\chi_1, \chi_2 : G \to k^\times$, then **both** Mathlib cohomology spaces
`groupCohomology.H1 (charTwistRep χ₁ χ₂)` and `groupCohomology.H1 (charTwistRep χ₂ χ₁)` are
nontrivial, realized by full free rank-$2$ $G$-stable DVR lattices $L_{12}, L_{21} \subseteq K^2$
with non-semisimple reductions in opposite directions. -/
theorem ribet_complete_dvr_dual_h1_synthesis {ϖ : R} (hϖ : Irreducible ϖ)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) K)
    (hirr : IsIrreducibleRep (matGLToLinRep ρ))
    (L₀ : GStableDvrLattice R K (matGLToLinRep ρ))
    (χ₁ χ₂ : G →* (IsLocalRing.ResidueField R)ˣ)
    (Ψ₀ : (↥L₀.carrier ⧸ (ϖ • (⊤ : Submodule R ↥L₀.carrier))) ≃ₗ[R]
      (IsLocalRing.ResidueField R × IsLocalRing.ResidueField R))
    (hΨ₀ : ∀ g : G, ∀ q, Ψ₀ (L₀.residualEnd ϖ g q) =
      ((χ₁ g : IsLocalRing.ResidueField R) * (Ψ₀ q).1,
        (χ₂ g : IsLocalRing.ResidueField R) * (Ψ₀ q).2)) :
    Nontrivial (groupCohomology.H1 (charTwistRep χ₁ χ₂)) ∧
      Nontrivial (groupCohomology.H1 (charTwistRep χ₂ χ₁)) ∧
      (∃ (L₁₂ : GStableDvrLattice R K (matGLToLinRep ρ))
          (c₁₂ : CharExtCocycle (IsLocalRing.ResidueField R) G χ₁ χ₂),
        Nonempty (Module.Basis (Fin 2) R ↥L₁₂.carrier) ∧
        charExtOneEquivH1 χ₁ χ₂ (charExtOneClass c₁₂) ≠ 0 ∧
        (¬ ∃ (v : Fin 2 → IsLocalRing.ResidueField R)
            (μ : G → IsLocalRing.ResidueField R),
          v 1 ≠ 0 ∧ ∀ g : G, (charUpperTriMat c₁₂ g).mulVec v = μ g • v) ∧
        ∃ Ψ₁₂ : (↥L₁₂.carrier ⧸ (ϖ • (⊤ : Submodule R ↥L₁₂.carrier))) ≃ₗ[R]
            (IsLocalRing.ResidueField R × IsLocalRing.ResidueField R),
          ∀ g : G, ∀ q, Ψ₁₂ (L₁₂.residualEnd ϖ g q) =
            blockExtRep (charToExtCocycle χ₁ χ₂ c₁₂) g (Ψ₁₂ q)) ∧
      (∃ (L₂₁ : GStableDvrLattice R K (matGLToLinRep ρ))
          (c₂₁ : CharExtCocycle (IsLocalRing.ResidueField R) G χ₂ χ₁),
        Nonempty (Module.Basis (Fin 2) R ↥L₂₁.carrier) ∧
        charExtOneEquivH1 χ₂ χ₁ (charExtOneClass c₂₁) ≠ 0 ∧
        (¬ ∃ (v : Fin 2 → IsLocalRing.ResidueField R)
            (μ : G → IsLocalRing.ResidueField R),
          v 1 ≠ 0 ∧ ∀ g : G, (charUpperTriMat c₂₁ g).mulVec v = μ g • v) ∧
        ∃ Ψ₂₁ : (↥L₂₁.carrier ⧸ (ϖ • (⊤ : Submodule R ↥L₂₁.carrier))) ≃ₗ[R]
            (IsLocalRing.ResidueField R × IsLocalRing.ResidueField R),
          ∀ g : G, ∀ q, Ψ₂₁ (L₂₁.residualEnd ϖ g q) =
            blockExtRep (charToExtCocycle χ₂ χ₁ c₂₁) g (Ψ₂₁ q)) := by
  obtain ⟨b₀⟩ := nonempty_basis_fin_of_isFullDvrLattice hϖ L₀.isFull
  let ρ_int := intGLOfBasis b₀
  let E_K := basisKEquiv b₀
  have hirr_int : IsIrreducibleRep (matGLToLinRep ((mapGLHom (algebraMap R K)).comp ρ_int)) := by
    refine ⟨inferInstance, fun W hW => ?_⟩
    let W' := W.map E_K.toLinearMap
    have hW'_st : IsGStable (matGLToLinRep ρ) W' := by
      rw [isGStable_iff]
      rintro g _ ⟨w, hw, rfl⟩
      exact ⟨_, isGStable_iff.mp hW g w hw, (basisKEquiv_intertwine b₀ g w).symm⟩
    rcases hirr.2 W' hW'_st with hbot | htop
    · refine Or.inl (eq_bot_iff.mpr fun w hw => E_K.map_eq_zero_iff.mp ?_)
      have hm : E_K w ∈ W' := ⟨w, hw, rfl⟩
      rwa [hbot, Submodule.mem_bot] at hm
    · refine Or.inr (eq_top_iff.mpr fun w _ => ?_)
      have hm : E_K w ∈ W' := htop ▸ trivial
      rcases hm with ⟨u, hu, huw⟩
      change E_K u = E_K w at huw
      rwa [← E_K.injective huw]
  let E_R : (Fin 2 → R) →ₗ[R] (Fin 2 → K) :=
    (E_K.toLinearMap.restrictScalars R).comp (piAlgebraMap R K 2)
  have hER_inj : Function.Injective E_R := E_K.injective.comp (piAlgebraMap_injective R K 2)
  have hER_eq : ∀ g : G, ∀ x : Fin 2 → R,
      matGLToLinRep ρ g (E_R x) = E_R (matGLToLinRep ρ_int g x) := fun g x => by
    change matGLToLinRep ρ g (E_K (piAlgebraMap R K 2 x)) =
      E_K (piAlgebraMap R K 2 (matGLToLinRep ρ_int g x))
    rw [basisKEquiv_intertwine]
    congr 1
    ext i
    simp [ρ_int, matGLToLinRep_apply, coe_mapGLHom_apply, Matrix.mulVec, dotProduct]
  have htop_map : (⊤ : Submodule R (Fin 2 → R)).map E_R = L₀.carrier := by
    ext v
    simp only [Submodule.mem_map, Submodule.mem_top, true_and]
    refine ⟨fun ⟨x, hx⟩ => hx ▸ ?_, fun hv => ⟨fun j => b₀.repr ⟨v, hv⟩ j, ?_⟩⟩
    · change (∑ j : Fin 2, algebraMap R K (x j) • (b₀ j : Fin 2 → K)) ∈ L₀.carrier
      simp only [algebraMap_smul]
      exact L₀.carrier.sum_mem fun j _ => L₀.carrier.smul_mem (x j) (b₀ j).2
    · change (∑ j : Fin 2, algebraMap R K (b₀.repr ⟨v, hv⟩ j) • (b₀ j : Fin 2 → K)) = v
      simp only [algebraMap_smul]
      have hsum := congrArg Subtype.val (b₀.sum_repr ⟨v, hv⟩)
      rwa [Submodule.coe_sum] at hsum
  let e_res : IsLocalRing.ResidueField R ≃+* (R ⧸ Ideal.span {ϖ}) :=
    Ideal.quotEquivOfEq hϖ.maximalIdeal_eq
  let e_res_lin : IsLocalRing.ResidueField R ≃ₗ[R] (R ⧸ Ideal.span {ϖ}) :=
    Submodule.quotEquivOfEq _ _ hϖ.maximalIdeal_eq
  have hb₀_val : ∀ x : Fin 2 → R, ((b₀.equivFun.symm x : ↥L₀.carrier) : Fin 2 → K) = E_R x :=
    fun x => by
      rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
      change (∑ j : Fin 2, x j • (b₀ j : Fin 2 → K)) =
        ∑ j : Fin 2, algebraMap R K (x j) • (b₀ j : Fin 2 → K)
      simp only [algebraMap_smul]
  let eQ₀ : ((Fin 2 → R) ⧸ (ϖ • (⊤ : Submodule R (Fin 2 → R)))) ≃ₗ[R]
      (↥L₀.carrier ⧸ (ϖ • (⊤ : Submodule R ↥L₀.carrier))) :=
    Submodule.Quotient.equiv (ϖ • (⊤ : Submodule R (Fin 2 → R)))
      (ϖ • (⊤ : Submodule R ↥L₀.carrier)) b₀.equivFun.symm (by
        ext y
        simp)
  let Φ₀ := eQ₀.trans (Ψ₀.trans (e_res_lin.prodCongr e_res_lin))
  let χ₁' := (Units.map e_res.toMonoidHom).comp χ₁
  let χ₂' := (Units.map e_res.toMonoidHom).comp χ₂
  have hΦ₀ : ∀ g : G, ∀ q, Φ₀ (modUniformizerRep ϖ (matGLToLinRep ρ_int) g q) =
      ((χ₁' g : R ⧸ Ideal.span {ϖ}) * (Φ₀ q).1, (χ₂' g : R ⧸ Ideal.span {ϖ}) * (Φ₀ q).2) :=
    fun g q => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hstep : eQ₀ (modUniformizerRep ϖ (matGLToLinRep ρ_int) g (Submodule.Quotient.mk x)) =
          L₀.residualEnd ϖ g (eQ₀ (Submodule.Quotient.mk x)) := by
        change Submodule.Quotient.mk (b₀.equivFun.symm (matGLToLinRep ρ_int g x)) =
          L₀.residualEnd ϖ g (Submodule.Quotient.mk (b₀.equivFun.symm x))
        rw [GStableDvrLattice.residualEnd_mk]
        refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
        change ((b₀.equivFun.symm (matGLToLinRep ρ_int g x) : ↥L₀.carrier) : Fin 2 → K) =
          matGLToLinRep ρ g ((b₀.equivFun.symm x : ↥L₀.carrier) : Fin 2 → K)
        rw [hb₀_val, hb₀_val, hER_eq]
      have htrans : Φ₀ (modUniformizerRep ϖ (matGLToLinRep ρ_int) g (Submodule.Quotient.mk x)) =
          (e_res_lin.prodCongr e_res_lin)
            (Ψ₀ (eQ₀ (modUniformizerRep ϖ (matGLToLinRep ρ_int) g (Submodule.Quotient.mk x)))) :=
        rfl
      rw [htrans, hstep, hΨ₀]
      exact Prod.ext (map_mul e_res _ _) (map_mul e_res _ _)
  obtain ⟨⟨L', m₁, hL', hpow₁, ⟨b_L'⟩, c₂₁', hc₂₁'_ne, Ψ₂₁', hΨ₂₁'⟩,
      ⟨L'', m₂, hL'', hpow₂, ⟨b_L''⟩, c₁₂', hc₁₂'_ne, Ψ₁₂', hΨ₁₂'⟩⟩ :=
    ribet_nonsplit_dual_char_lattices_fin_two hϖ ρ_int hirr_int χ₁' χ₂' Φ₀ hΦ₀
  let L₁₂ := embedIntSublattice hϖ L₀ E_R hER_inj hER_eq htop_map hL'' hpow₂
  let L₂₁ := embedIntSublattice hϖ L₀ E_R hER_inj hER_eq htop_map hL' hpow₁
  let c₁₂ := transportCharExtCocycle e_res c₁₂'
  let c₂₁ := transportCharExtCocycle e_res c₂₁'
  have hc₁₂_ne := charExtOneClass_transport_ne_zero e_res hc₁₂'_ne
  have hc₂₁_ne := charExtOneClass_transport_ne_zero e_res hc₂₁'_ne
  have hh1_12 : charExtOneEquivH1 χ₁ χ₂ (charExtOneClass c₁₂) ≠ 0 := fun h0 =>
    hc₁₂_ne ((charExtOneEquivH1 χ₁ χ₂).map_eq_zero_iff.mp h0)
  have hh1_21 : charExtOneEquivH1 χ₂ χ₁ (charExtOneClass c₂₁) ≠ 0 := fun h0 =>
    hc₂₁_ne ((charExtOneEquivH1 χ₂ χ₁).map_eq_zero_iff.mp h0)
  let eQ₁₂ := modQuotMapEquiv E_R hER_inj L'' ϖ
  let eQ₂₁ := modQuotMapEquiv E_R hER_inj L' ϖ
  let Ψ₁₂ := eQ₁₂.symm.trans (Ψ₁₂'.trans (e_res_lin.symm.prodCongr e_res_lin.symm))
  let Ψ₂₁ := eQ₂₁.symm.trans (Ψ₂₁'.trans (e_res_lin.symm.prodCongr e_res_lin.symm))
  have hinter₁₂ : ∀ g : G, ∀ q, Ψ₁₂ (L₁₂.residualEnd ϖ g q) =
      blockExtRep (charToExtCocycle χ₁ χ₂ c₁₂) g (Ψ₁₂ q) := fun g q => by
    obtain ⟨⟨_, ⟨x, hx, rfl⟩⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    let mk₁₂ (y : Fin 2 → R) (hy : y ∈ L'') :
        ↥L₁₂.carrier ⧸ (ϖ • (⊤ : Submodule R ↥L₁₂.carrier)) :=
      Submodule.Quotient.mk (p := ϖ • (⊤ : Submodule R ↥L₁₂.carrier)) ⟨E_R y, ⟨y, hy, rfl⟩⟩
    have hsymm : ∀ (y : Fin 2 → R) (hy : y ∈ L''),
        eQ₁₂.symm (mk₁₂ y hy) = Submodule.Quotient.mk ⟨y, hy⟩ := fun y hy =>
      eQ₁₂.injective (eQ₁₂.apply_symm_apply _)
    have hact : L₁₂.residualEnd ϖ g (mk₁₂ x hx) =
        mk₁₂ (matGLToLinRep ρ_int g x) (isGStable_iff.mp hL'' g x hx) := by
      dsimp only [mk₁₂]
      rw [GStableDvrLattice.residualEnd_mk]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (hER_eq g x))
    have hmod : (Submodule.Quotient.mk ⟨matGLToLinRep ρ_int g x, isGStable_iff.mp hL'' g x hx⟩ :
          ↥L'' ⧸ (ϖ • (⊤ : Submodule R ↥L''))) =
        modUniformizerRep ϖ (subrepOfStable (matGLToLinRep ρ_int) L'' hL'') g
          (Submodule.Quotient.mk ⟨x, hx⟩) := rfl
    change (e_res_lin.symm.prodCongr e_res_lin.symm)
        (Ψ₁₂' (eQ₁₂.symm (L₁₂.residualEnd ϖ g (mk₁₂ x hx)))) =
      blockExtRep (charToExtCocycle χ₁ χ₂ c₁₂) g
        ((e_res_lin.symm.prodCongr e_res_lin.symm) (Ψ₁₂' (eQ₁₂.symm (mk₁₂ x hx))))
    rw [hact, hsymm _ (isGStable_iff.mp hL'' g x hx), hsymm x hx, hmod,
      hΨ₁₂' g (Submodule.Quotient.mk ⟨x, hx⟩)]
    have hχ₁' : (χ₁' g : R ⧸ Ideal.span {ϖ}) = e_res (χ₁ g : IsLocalRing.ResidueField R) := rfl
    have hχ₂' : (χ₂' g : R ⧸ Ideal.span {ϖ}) = e_res (χ₂ g : IsLocalRing.ResidueField R) := rfl
    refine Prod.ext ?_ ?_
    · change e_res.symm ((χ₁' g : _) * (Ψ₁₂' _).1 + c₁₂'.1 g * (Ψ₁₂' _).2) = _
      rw [hχ₁', map_add, map_mul, map_mul, e_res.symm_apply_apply]
      rfl
    · change e_res.symm ((χ₂' g : _) * (Ψ₁₂' _).2) = _
      rw [hχ₂', map_mul, e_res.symm_apply_apply]
      rfl
  have hinter₂₁ : ∀ g : G, ∀ q, Ψ₂₁ (L₂₁.residualEnd ϖ g q) =
      blockExtRep (charToExtCocycle χ₂ χ₁ c₂₁) g (Ψ₂₁ q) := fun g q => by
    obtain ⟨⟨_, ⟨x, hx, rfl⟩⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    let mk₂₁ (y : Fin 2 → R) (hy : y ∈ L') :
        ↥L₂₁.carrier ⧸ (ϖ • (⊤ : Submodule R ↥L₂₁.carrier)) :=
      Submodule.Quotient.mk (p := ϖ • (⊤ : Submodule R ↥L₂₁.carrier)) ⟨E_R y, ⟨y, hy, rfl⟩⟩
    have hsymm : ∀ (y : Fin 2 → R) (hy : y ∈ L'),
        eQ₂₁.symm (mk₂₁ y hy) = Submodule.Quotient.mk ⟨y, hy⟩ := fun y hy =>
      eQ₂₁.injective (eQ₂₁.apply_symm_apply _)
    have hact : L₂₁.residualEnd ϖ g (mk₂₁ x hx) =
        mk₂₁ (matGLToLinRep ρ_int g x) (isGStable_iff.mp hL' g x hx) := by
      dsimp only [mk₂₁]
      rw [GStableDvrLattice.residualEnd_mk]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (hER_eq g x))
    have hmod : (Submodule.Quotient.mk ⟨matGLToLinRep ρ_int g x, isGStable_iff.mp hL' g x hx⟩ :
          ↥L' ⧸ (ϖ • (⊤ : Submodule R ↥L'))) =
        modUniformizerRep ϖ (subrepOfStable (matGLToLinRep ρ_int) L' hL') g
          (Submodule.Quotient.mk ⟨x, hx⟩) := rfl
    change (e_res_lin.symm.prodCongr e_res_lin.symm)
        (Ψ₂₁' (eQ₂₁.symm (L₂₁.residualEnd ϖ g (mk₂₁ x hx)))) =
      blockExtRep (charToExtCocycle χ₂ χ₁ c₂₁) g
        ((e_res_lin.symm.prodCongr e_res_lin.symm) (Ψ₂₁' (eQ₂₁.symm (mk₂₁ x hx))))
    rw [hact, hsymm _ (isGStable_iff.mp hL' g x hx), hsymm x hx, hmod,
      hΨ₂₁' g (Submodule.Quotient.mk ⟨x, hx⟩)]
    have hχ₁' : (χ₁' g : R ⧸ Ideal.span {ϖ}) = e_res (χ₁ g : IsLocalRing.ResidueField R) := rfl
    have hχ₂' : (χ₂' g : R ⧸ Ideal.span {ϖ}) = e_res (χ₂ g : IsLocalRing.ResidueField R) := rfl
    refine Prod.ext ?_ ?_
    · change e_res.symm ((χ₂' g : _) * (Ψ₂₁' _).1 + c₂₁'.1 g * (Ψ₂₁' _).2) = _
      rw [hχ₂', map_add, map_mul, map_mul, e_res.symm_apply_apply]
      rfl
    · change e_res.symm ((χ₁' g : _) * (Ψ₂₁' _).2) = _
      rw [hχ₁', map_mul, e_res.symm_apply_apply]
      rfl
  exact ⟨⟨_, 0, hh1_12⟩, ⟨_, 0, hh1_21⟩,
    ⟨L₁₂, c₁₂, ⟨b_L''.map (L''.equivMapOfInjective E_R hER_inj)⟩, hh1_12,
      (charExtOneClass_ne_zero_iff_no_compl_eigenvector c₁₂).mp hc₁₂_ne, Ψ₁₂, hinter₁₂⟩,
    ⟨L₂₁, c₂₁, ⟨b_L'.map (L'.equivMapOfInjective E_R hER_inj)⟩, hh1_21,
      (charExtOneClass_ne_zero_iff_no_compl_eigenvector c₂₁).mp hc₂₁_ne, Ψ₂₁, hinter₂₁⟩⟩

/-- **Characteristic-$p$ Metabelian Commutator Corollary of Ribet's Dual Lattice Theorem**:
When the residue field $k = R / \mathfrak{m}$ has prime characteristic $p$ and $\chi_1 \ne \chi_2$,
both dual non-semisimple lattices $L_{12}, L_{21} \subseteq K^2$ from
`ribet_complete_dvr_dual_h1_synthesis` yield residual upper-triangular representations whose images
in $\mathrm{GL}_2(k)$ contain group commutators of exact multiplicative order $p$. -/
theorem ribet_complete_dvr_dual_commutator_order_char {ϖ : R} (hϖ : Irreducible ϖ)
    {p : ℕ} [Fact (Nat.Prime p)] [CharP (IsLocalRing.ResidueField R) p]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) K)
    (hirr : IsIrreducibleRep (matGLToLinRep ρ))
    (L₀ : GStableDvrLattice R K (matGLToLinRep ρ))
    (χ₁ χ₂ : G →* (IsLocalRing.ResidueField R)ˣ) (hχ : χ₁ ≠ χ₂)
    (Ψ₀ : (↥L₀.carrier ⧸ (ϖ • (⊤ : Submodule R ↥L₀.carrier))) ≃ₗ[R]
      (IsLocalRing.ResidueField R × IsLocalRing.ResidueField R))
    (hΨ₀ : ∀ g : G, ∀ q, Ψ₀ (L₀.residualEnd ϖ g q) =
      ((χ₁ g : IsLocalRing.ResidueField R) * (Ψ₀ q).1,
        (χ₂ g : IsLocalRing.ResidueField R) * (Ψ₀ q).2)) :
    (∃ (L₁₂ : GStableDvrLattice R K (matGLToLinRep ρ))
        (c₁₂ : CharExtCocycle (IsLocalRing.ResidueField R) G χ₁ χ₂),
      charExtOneEquivH1 χ₁ χ₂ (charExtOneClass c₁₂) ≠ 0 ∧
      (∃ h₀ g : G, orderOf (charUpperTriRep c₁₂ (h₀ * g * h₀⁻¹ * g⁻¹)) = p) ∧
      ∃ Ψ₁₂ : (↥L₁₂.carrier ⧸ (ϖ • (⊤ : Submodule R ↥L₁₂.carrier))) ≃ₗ[R]
          (IsLocalRing.ResidueField R × IsLocalRing.ResidueField R),
        ∀ g : G, ∀ q, Ψ₁₂ (L₁₂.residualEnd ϖ g q) =
          blockExtRep (charToExtCocycle χ₁ χ₂ c₁₂) g (Ψ₁₂ q)) ∧
    (∃ (L₂₁ : GStableDvrLattice R K (matGLToLinRep ρ))
        (c₂₁ : CharExtCocycle (IsLocalRing.ResidueField R) G χ₂ χ₁),
      charExtOneEquivH1 χ₂ χ₁ (charExtOneClass c₂₁) ≠ 0 ∧
      (∃ h₀ g : G, orderOf (charUpperTriRep c₂₁ (h₀ * g * h₀⁻¹ * g⁻¹)) = p) ∧
      ∃ Ψ₂₁ : (↥L₂₁.carrier ⧸ (ϖ • (⊤ : Submodule R ↥L₂₁.carrier))) ≃ₗ[R]
          (IsLocalRing.ResidueField R × IsLocalRing.ResidueField R),
        ∀ g : G, ∀ q, Ψ₂₁ (L₂₁.residualEnd ϖ g q) =
          blockExtRep (charToExtCocycle χ₂ χ₁ c₂₁) g (Ψ₂₁ q)) := by
  obtain ⟨_, _, ⟨L₁₂, c₁₂, _, hh1_12, _, Ψ₁₂, hΨ₁₂⟩, ⟨L₂₁, c₂₁, _, hh1_21, _, Ψ₂₁, hΨ₂₁⟩⟩ :=
    ribet_complete_dvr_dual_h1_synthesis hϖ ρ hirr L₀ χ₁ χ₂ Ψ₀ hΨ₀
  have hc₁₂_ne : charExtOneClass c₁₂ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hh1_12
    exact hh1_12 rfl
  have hc₂₁_ne : charExtOneClass c₂₁ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hh1_21
    exact hh1_21 rfl
  exact ⟨⟨L₁₂, c₁₂, hh1_12, exists_commutator_orderOf_eq_char hχ c₁₂ hc₁₂_ne, Ψ₁₂, hΨ₁₂⟩,
    ⟨L₂₁, c₂₁, hh1_21, exists_commutator_orderOf_eq_char hχ.symm c₂₁ hc₂₁_ne, Ψ₂₁, hΨ₂₁⟩⟩

end CompleteDvrDualH1Master

/-! ### 3. Unified Ribet, Fractional GMA, and `groupCohomology.H1` Master Synthesis -/

section UnifiedRibetFractionalGmaSynthesis

universe u
variable {R K G : Type u} [CommRing R] [IsDomain R]
  [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [Field K] [Algebra R K] [IsFractionRing R K] [Group G]

/-- **Unified Complete-DVR Fractional GMA and Dual `groupCohomology.H1` Master Synthesis**:
Composes all six leaf modules with `FractionalGmaBridge` over an adically complete DVR $R$ with
uniformizer $\varpi$, fraction field $K$, and residue field $k$. Given fractional $R$-submodules
$B, C \subseteq K$ with $B$ a full $R$-lattice in $K$ and $B \cdot C \subseteq \mathfrak{m}_R$, a
GMA unit representation $\rho_{\mathrm{GMA}} : G \to (\mathrm{GmaTwoBlock}\ P)^\times$ normalized
at $g_0$ with $b(\rho_{\mathrm{GMA}}(G))$ generating $B$, and an irreducible generic-fiber matrix
representation $\rho_K : G \to \mathrm{GL}_2(K)$ with split initial lattice $L_0$:
1. Primitive rescaling normalizes $\varpi^m B = R$ while leaving `totalReducibilityIdeal P`
   invariant,
2. `gmaDualToGroupH1` embeds $\mathrm{Hom}_R(B, k)$ injectively into
   `groupCohomology.H1 (charTwistRep χ₁ χ₂)` and produces a nonzero cohomology class, and
3. Both `groupCohomology.H1 (charTwistRep χ₁ χ₂)` and `groupCohomology.H1 (charTwistRep χ₂ χ₁)` are
   realized by full free rank-$2$ $G$-stable DVR lattices $L_{12}, L_{21} \subseteq K^2$. -/
theorem ribet_fractionalGma_unified_h1_synthesis {ϖ : R} (hϖ : Irreducible ϖ)
    {B C : Submodule R K} (hB : IsFullDvrLattice K B) (hBC : IsIntegralFractionalPair R B C)
    (hP : totalReducibilityIdeal (fractionalGmaPairing hBC) ≤ IsLocalRing.maximalIdeal R)
    (ρ_gma : G →* (GmaTwoBlock (fractionalGmaPairing hBC))ˣ) {g₀ : G}
    (hχ : residualCharFirst (fractionalGmaPairing hBC) hP ρ_gma g₀ ≠
      residualCharSecond (fractionalGmaPairing hBC) hP ρ_gma g₀)
    (hb₀ : (ρ_gma g₀).1.b = 0)
    (hspan : Submodule.span R (Set.range (fun g : G => (ρ_gma g).1.b)) = ⊤)
    (ρ_K : G →* Matrix.GeneralLinearGroup (Fin 2) K)
    (hirr : IsIrreducibleRep (matGLToLinRep ρ_K))
    (L₀ : GStableDvrLattice R K (matGLToLinRep ρ_K))
    (Ψ₀ : (↥L₀.carrier ⧸ (ϖ • (⊤ : Submodule R ↥L₀.carrier))) ≃ₗ[R]
      (IsLocalRing.ResidueField R × IsLocalRing.ResidueField R))
    (hΨ₀ : ∀ g : G, ∀ q, Ψ₀ (L₀.residualEnd ϖ g q) =
      ((residualCharFirst (fractionalGmaPairing hBC) hP ρ_gma g : IsLocalRing.ResidueField R) *
          (Ψ₀ q).1,
        (residualCharSecond (fractionalGmaPairing hBC) hP ρ_gma g : IsLocalRing.ResidueField R) *
          (Ψ₀ q).2)) :
    let P := fractionalGmaPairing hBC
    let χ₁ := residualCharFirst P hP ρ_gma
    let χ₂ := residualCharSecond P hP ρ_gma
    totalReducibilityIdeal P = fractionalProductIdeal R B C ∧
      (∃ m : ℤ,
        (((algebraMap R K ϖ) ^ m) • B) = integralSubmodule R K ∧
        totalReducibilityIdeal (fractionalGmaPairing (hBC.zpow_uniformizer hϖ m)) =
          totalReducibilityIdeal P) ∧
      (Function.Injective (gmaDualToGroupH1 P hP ρ_gma) ∧
        ∃ f : ↥B →ₗ[R] IsLocalRing.ResidueField R, gmaDualToGroupH1 P hP ρ_gma f ≠ 0) ∧
      Nontrivial (groupCohomology.H1 (charTwistRep χ₁ χ₂)) ∧
      Nontrivial (groupCohomology.H1 (charTwistRep χ₂ χ₁)) := by
  intro P χ₁ χ₂
  have _ : Module.Finite R ↥B := hB.finite
  have _ : Nontrivial ↥B := Submodule.nontrivial_iff_ne_bot.mpr hB.ne_bot
  obtain ⟨f, hf_ne, _⟩ :=
    exists_gmaDualToGroupH1_ne_zero_of_fg_nontrivial P hP ρ_gma hχ hb₀ hspan
  obtain ⟨hnt₁₂, hnt₂₁, _, _⟩ :=
    ribet_complete_dvr_dual_h1_synthesis hϖ ρ_K hirr L₀ χ₁ χ₂ Ψ₀ hΨ₀
  exact ⟨totalReducibilityIdeal_fractionalGmaPairing hBC,
    exists_primitive_rescale_fractionalGma hϖ hB hBC,
    ⟨gmaDualToGroupH1_injective P hP ρ_gma hχ hb₀ hspan, f, hf_ne⟩,
    hnt₁₂, hnt₂₁⟩

end UnifiedRibetFractionalGmaSynthesis

/-! ### 4. Joint $5$-adic and $2$-adic Witnesses and Unified Three-Hypothesis Sharpness -/

section JointWitnessesAndSharpness

local instance instFactPrimeFiveSyn : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrimeTwoSyn : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- **Unconditional $2$-adic Producer for `piAlgebraMap` and `stdIntGStableLattice`**:
Over $\mathbb{Z}_2 \subset \mathbb{Q}_2$, `piAlgebraMap ℤ_[2] ℚ_[2] 2` embeds $\mathbb{Z}_2^2$
injectively onto `stdIntGStableLattice ℤ_[2] ℚ_[2] (MonoidHom.id (GL_2(ℤ_[2])))` with a free
rank-$2$ $\mathbb{Z}_2$-basis. -/
theorem padicTwo_stdIntGStableLattice_witness :
    let ρ₂ := MonoidHom.id (Matrix.GeneralLinearGroup (Fin 2) ℤ_[2])
    let L₂ := stdIntGStableLattice ℤ_[2] ℚ_[2] ρ₂
    Function.Injective (piAlgebraMap ℤ_[2] ℚ_[2] 2) ∧
      LinearMap.range (piAlgebraMap ℤ_[2] ℚ_[2] 2) = L₂.carrier ∧
      Nonempty (Module.Basis (Fin 2) ℤ_[2] ↥L₂.carrier) :=
  ⟨piAlgebraMap_injective ℤ_[2] ℚ_[2] 2,
    range_piAlgebraMap_eq_stdLattice ℤ_[2] ℚ_[2] 2,
    nonempty_basis_fin_of_isFullDvrLattice (PadicInt.irreducible_p (p := 2))
      (stdIntGStableLattice ℤ_[2] ℚ_[2]
        (MonoidHom.id (Matrix.GeneralLinearGroup (Fin 2) ℤ_[2]))).isFull⟩

/-- **Simultaneous $5$-adic Dual `groupCohomology.H1` and `GStableDvrLattice` Witness**:
Lifting `RibetSharpness.padicFive_ribet_dual_char_witness` via `charExtOneEquivH1` and
`embedIntSublattice` yields simultaneously nontrivial Mathlib cohomology spaces
`groupCohomology.H1 (charTwistRep 1 padicFiveDetChar)` and
`groupCohomology.H1 (charTwistRep padicFiveDetChar 1)` realized by two full free rank-$2$
`GStableDvrLattice`s in $\mathbb{Q}_5^2$. -/
theorem padicFive_ribet_dual_h1_witness :
    let k := ℤ_[5] ⧸ Ideal.span {(5 : ℤ_[5])}
    let ρ₅ := (mapGLHom (algebraMap ℤ_[5] ℚ_[5])).comp padicFiveRibetGroup.subtype
    let L₀ := stdIntGStableLattice ℤ_[5] ℚ_[5] padicFiveRibetGroup.subtype
    LinearMap.range (piAlgebraMap ℤ_[5] ℚ_[5] 2) = L₀.carrier ∧
      (1 : padicFiveRibetGroup →* kˣ) ≠ padicFiveDetChar ∧
      Nontrivial (groupCohomology.H1 (charTwistRep 1 padicFiveDetChar)) ∧
      Nontrivial (groupCohomology.H1 (charTwistRep padicFiveDetChar 1)) ∧
      (∃ (L₁₂ : GStableDvrLattice ℤ_[5] ℚ_[5] (matGLToLinRep ρ₅))
          (c₁₂ : CharExtCocycle k padicFiveRibetGroup 1 padicFiveDetChar),
        Nonempty (Module.Basis (Fin 2) ℤ_[5] ↥L₁₂.carrier) ∧
        charExtOneEquivH1 1 padicFiveDetChar (charExtOneClass c₁₂) ≠ 0) ∧
      (∃ (L₂₁ : GStableDvrLattice ℤ_[5] ℚ_[5] (matGLToLinRep ρ₅))
          (c₂₁ : CharExtCocycle k padicFiveRibetGroup padicFiveDetChar 1),
        Nonempty (Module.Basis (Fin 2) ℤ_[5] ↥L₂₁.carrier) ∧
        charExtOneEquivH1 padicFiveDetChar 1 (charExtOneClass c₂₁) ≠ 0) := by
  intro k ρ₅ L₀
  obtain ⟨⟨L', m₁, hL', hpow₁, ⟨b₁⟩, c₂₁, hc₂₁_ne, _⟩,
      ⟨L'', m₂, hL'', hpow₂, ⟨b₂⟩, c₁₂, hc₁₂_ne, _⟩⟩ := padicFive_ribet_dual_char_witness
  have hrange : LinearMap.range (piAlgebraMap ℤ_[5] ℚ_[5] 2) = L₀.carrier :=
    range_piAlgebraMap_eq_stdLattice ℤ_[5] ℚ_[5] 2
  have htop_map : (⊤ : Submodule ℤ_[5] (Fin 2 → ℤ_[5])).map (piAlgebraMap ℤ_[5] ℚ_[5] 2) =
      L₀.carrier := by
    rw [Submodule.map_top]
    exact hrange
  have hER_eq : ∀ g : padicFiveRibetGroup, ∀ x : Fin 2 → ℤ_[5],
      matGLToLinRep ρ₅ g (piAlgebraMap ℤ_[5] ℚ_[5] 2 x) =
        piAlgebraMap ℤ_[5] ℚ_[5] 2 (matGLToLinRep padicFiveRibetGroup.subtype g x) := fun g x => by
    ext i
    simp [ρ₅, matGLToLinRep_apply, coe_mapGLHom_apply, Matrix.mulVec, dotProduct]
  let L₁₂ := embedIntSublattice irreducible_five_padicInt L₀ (piAlgebraMap ℤ_[5] ℚ_[5] 2)
    (piAlgebraMap_injective ℤ_[5] ℚ_[5] 2) hER_eq htop_map hL'' hpow₂
  let L₂₁ := embedIntSublattice irreducible_five_padicInt L₀ (piAlgebraMap ℤ_[5] ℚ_[5] 2)
    (piAlgebraMap_injective ℤ_[5] ℚ_[5] 2) hER_eq htop_map hL' hpow₁
  have hh1_12 : charExtOneEquivH1 1 padicFiveDetChar (charExtOneClass c₁₂) ≠ 0 := fun h0 =>
    hc₁₂_ne ((charExtOneEquivH1 1 padicFiveDetChar).map_eq_zero_iff.mp h0)
  have hh1_21 : charExtOneEquivH1 padicFiveDetChar 1 (charExtOneClass c₂₁) ≠ 0 := fun h0 =>
    hc₂₁_ne ((charExtOneEquivH1 padicFiveDetChar 1).map_eq_zero_iff.mp h0)
  exact ⟨hrange, padicFiveDetChar_ne_one, ⟨_, 0, hh1_12⟩, ⟨_, 0, hh1_21⟩,
    ⟨L₁₂, c₁₂, ⟨b₂.map (L''.equivMapOfInjective _ (piAlgebraMap_injective ℤ_[5] ℚ_[5] 2))⟩,
      hh1_12⟩,
    ⟨L₂₁, c₂₁, ⟨b₁.map (L'.equivMapOfInjective _ (piAlgebraMap_injective ℤ_[5] ℚ_[5] 2))⟩,
      hh1_21⟩⟩

/-- Residual determinant character `padicFiveRibetGroup →* (IsLocalRing.ResidueField ℤ_[5])ˣ`. -/
noncomputable def padicFiveResDetChar :
    padicFiveRibetGroup →* (IsLocalRing.ResidueField ℤ_[5])ˣ :=
  (Units.map (Ideal.quotEquivOfEq irreducible_five_padicInt.maximalIdeal_eq).symm.toMonoidHom).comp
    padicFiveDetChar

/-- **Direct Residue-Field Synthesis Witness over $\mathbb{Z}_5$**:
Instantiates `ribet_complete_dvr_dual_h1_synthesis` directly over `IsLocalRing.ResidueField ℤ_[5]`
for `padicFiveRibetGroup` and `padicFiveResDetChar`. -/
theorem padicFive_complete_dvr_synthesis_witness :
    (1 : padicFiveRibetGroup →* (IsLocalRing.ResidueField ℤ_[5])ˣ) ≠ padicFiveResDetChar ∧
      Nontrivial (groupCohomology.H1
        (charTwistRep (1 : padicFiveRibetGroup →* (IsLocalRing.ResidueField ℤ_[5])ˣ)
          padicFiveResDetChar)) ∧
      Nontrivial (groupCohomology.H1
        (charTwistRep padicFiveResDetChar
          (1 : padicFiveRibetGroup →* (IsLocalRing.ResidueField ℤ_[5])ˣ))) := by
  let e : (ℤ_[5] ⧸ Ideal.span {(5 : ℤ_[5])}) ≃+* IsLocalRing.ResidueField ℤ_[5] :=
    (Ideal.quotEquivOfEq irreducible_five_padicInt.maximalIdeal_eq).symm
  have hne : (1 : padicFiveRibetGroup →* (IsLocalRing.ResidueField ℤ_[5])ˣ) ≠
      padicFiveResDetChar := fun heq => by
    apply padicFiveDetChar_ne_one
    ext g
    have hg := congrArg Units.val (DFunLike.congr_fun heq g)
    change (1 : IsLocalRing.ResidueField ℤ_[5]) = e (padicFiveDetChar g : _) at hg
    exact e.injective ((map_one e).trans hg)
  obtain ⟨_, _, _, _, ⟨_, c₁₂, _, hh1_12⟩, ⟨_, c₂₁, _, hh1_21⟩⟩ := padicFive_ribet_dual_h1_witness
  have hc₁₂_ne : charExtOneClass c₁₂ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hh1_12
    exact hh1_12 rfl
  have hc₂₁_ne : charExtOneClass c₂₁ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hh1_21
    exact hh1_21 rfl
  let c₁₂_res : CharExtCocycle (IsLocalRing.ResidueField ℤ_[5]) padicFiveRibetGroup
      1 padicFiveResDetChar :=
    ⟨fun g => e (c₁₂.1 g), fun g h => by
      change e (c₁₂.1 (g * h)) = 1 * e (c₁₂.1 h) + e (c₁₂.1 g) * e (padicFiveDetChar h : _)
      rw [c₁₂.2 g h, map_add, map_mul, map_mul]
      change e 1 * e (c₁₂.1 h) + e (c₁₂.1 g) * e (padicFiveDetChar h : _) = _
      rw [map_one]⟩
  let c₂₁_res : CharExtCocycle (IsLocalRing.ResidueField ℤ_[5]) padicFiveRibetGroup
      padicFiveResDetChar 1 :=
    ⟨fun g => e (c₂₁.1 g), fun g h => by
      change e (c₂₁.1 (g * h)) = e (padicFiveDetChar g : _) * e (c₂₁.1 h) + e (c₂₁.1 g) * 1
      rw [c₂₁.2 g h, map_add, map_mul, map_mul]
      change e (padicFiveDetChar g : _) * e (c₂₁.1 h) + e (c₂₁.1 g) * e 1 = _
      rw [map_one]⟩
  have hc₁₂_res_ne : charExtOneClass c₁₂_res ≠ 0 := by
    intro h0
    rw [charExtOneClass_eq_zero_iff, mem_charExtCoboundary_iff] at h0
    rcases h0 with ⟨a, ha⟩
    apply hc₁₂_ne
    rw [charExtOneClass_eq_zero_iff, mem_charExtCoboundary_iff]
    refine ⟨e.symm a, Subtype.ext (funext fun g => ?_)⟩
    have hag := congrArg e.symm (congrFun (congrArg Subtype.val ha) g)
    change e.symm (a * (e (padicFiveDetChar g : _) - 1)) = e.symm (e (c₁₂.1 g)) at hag
    rw [map_mul, map_sub, map_one, e.symm_apply_apply, e.symm_apply_apply] at hag
    exact hag
  have hc₂₁_res_ne : charExtOneClass c₂₁_res ≠ 0 := by
    intro h0
    rw [charExtOneClass_eq_zero_iff, mem_charExtCoboundary_iff] at h0
    rcases h0 with ⟨a, ha⟩
    apply hc₂₁_ne
    rw [charExtOneClass_eq_zero_iff, mem_charExtCoboundary_iff]
    refine ⟨e.symm a, Subtype.ext (funext fun g => ?_)⟩
    have hag := congrArg e.symm (congrFun (congrArg Subtype.val ha) g)
    change e.symm (a * (1 - e (padicFiveDetChar g : _))) = e.symm (e (c₂₁.1 g)) at hag
    rw [map_mul, map_sub, map_one, e.symm_apply_apply, e.symm_apply_apply] at hag
    exact hag
  have hh₁₂ : charExtOneEquivH1 1 padicFiveResDetChar (charExtOneClass c₁₂_res) ≠ 0 := fun h0 =>
    hc₁₂_res_ne ((charExtOneEquivH1 1 padicFiveResDetChar).map_eq_zero_iff.mp h0)
  have hh₂₁ : charExtOneEquivH1 padicFiveResDetChar 1 (charExtOneClass c₂₁_res) ≠ 0 := fun h0 =>
    hc₂₁_res_ne ((charExtOneEquivH1 padicFiveResDetChar 1).map_eq_zero_iff.mp h0)
  exact ⟨hne, ⟨_, 0, hh₁₂⟩, ⟨_, 0, hh₂₁⟩⟩

/-- **Order-$5$ Residual Unipotent Commutator Witness on `padicFiveRibetGroup`**:
Over $k_5 = \mathbb{Z}_5 / \mathfrak{m}_{\mathbb{Z}_5}$ ($\mathrm{char}(k_5) = 5$), both dual
character directions $(1, \chi_{\det})$ and $(\chi_{\det}, 1)$ for `padicFiveResDetChar` realize
upper-triangular representations with commutators of exact multiplicative order $5$. -/
theorem padicFive_commutator_order_five_witness :
    (∃ c₁₂ : CharExtCocycle (IsLocalRing.ResidueField ℤ_[5]) padicFiveRibetGroup
        1 padicFiveResDetChar,
      ∃ h₀ g : padicFiveRibetGroup,
        orderOf (charUpperTriRep c₁₂ (h₀ * g * h₀⁻¹ * g⁻¹)) = 5) ∧
    (∃ c₂₁ : CharExtCocycle (IsLocalRing.ResidueField ℤ_[5]) padicFiveRibetGroup
        padicFiveResDetChar 1,
      ∃ h₀ g : padicFiveRibetGroup,
        orderOf (charUpperTriRep c₂₁ (h₀ * g * h₀⁻¹ * g⁻¹)) = 5) := by
  have _ : CharP (IsLocalRing.ResidueField ℤ_[5]) 5 :=
    ⟨fun n => by
      change IsLocalRing.residue ℤ_[5] (n : ℤ_[5]) = 0 ↔ 5 ∣ n
      rw [IsLocalRing.residue_eq_zero_iff, irreducible_five_padicInt.maximalIdeal_eq,
        Ideal.mem_span_singleton]
      refine ⟨fun ⟨q, hq⟩ => ?_, fun ⟨q, hq⟩ => ⟨q, by rw [hq, Nat.cast_mul, Nat.cast_ofNat]⟩⟩
      by_contra hndvd
      have hcop : Nat.Coprime 5 n := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hndvd
      have hbez : (1 : ℤ) = 5 * Nat.gcdA 5 n + n * Nat.gcdB 5 n := by
        have hgcd := Nat.gcd_eq_gcd_ab 5 n
        rw [hcop.gcd_eq_one, Nat.cast_one] at hgcd
        exact hgcd
      have hbez5 := congrArg (Int.castRingHom ℤ_[5]) hbez
      simp only [map_one, map_add, map_mul, map_ofNat, map_natCast] at hbez5
      rw [hq] at hbez5
      have hunit : (5 : ℤ_[5]) * ((Nat.gcdA 5 n : ℤ_[5]) + q * (Nat.gcdB 5 n : ℤ_[5])) = 1 := by
        linear_combination -hbez5
      exact irreducible_five_padicInt.not_isUnit (isUnit_iff_exists_inv.mpr ⟨_, hunit⟩)⟩
  obtain ⟨hne, hnt₁₂, hnt₂₁⟩ := padicFive_complete_dvr_synthesis_witness
  obtain ⟨x₁₂, hx₁₂⟩ := exists_ne (0 : groupCohomology.H1 (charTwistRep 1 padicFiveResDetChar))
  obtain ⟨x₂₁, hx₂₁⟩ := exists_ne (0 : groupCohomology.H1 (charTwistRep padicFiveResDetChar 1))
  obtain ⟨c₁₂, hc₁₂⟩ := Submodule.Quotient.mk_surjective _
    ((charExtOneEquivH1 1 padicFiveResDetChar).symm x₁₂)
  obtain ⟨c₂₁, hc₂₁⟩ := Submodule.Quotient.mk_surjective _
    ((charExtOneEquivH1 padicFiveResDetChar 1).symm x₂₁)
  have hc₁₂_ne : charExtOneClass c₁₂ ≠ 0 := by
    change Submodule.Quotient.mk c₁₂ ≠ 0
    rw [hc₁₂]
    exact fun h0 => hx₁₂ ((charExtOneEquivH1 1 padicFiveResDetChar).symm.map_eq_zero_iff.mp h0)
  have hc₂₁_ne : charExtOneClass c₂₁ ≠ 0 := by
    change Submodule.Quotient.mk c₂₁ ≠ 0
    rw [hc₂₁]
    exact fun h0 => hx₂₁ ((charExtOneEquivH1 padicFiveResDetChar 1).symm.map_eq_zero_iff.mp h0)
  exact ⟨⟨c₁₂, exists_commutator_orderOf_eq_char hne c₁₂ hc₁₂_ne⟩,
    ⟨c₂₁, exists_commutator_orderOf_eq_char hne.symm c₂₁ hc₂₁_ne⟩⟩

/-- **Concrete $5$-adic Fractional GMA Order and `groupCohomology.H1` Producer**:
Over $\mathbb{Z}_5 \subset \mathbb{Q}_5$, the fractional pair $(5\mathbb{Z}_5, 5\mathbb{Z}_5)$ has
`totalReducibilityIdeal` equal to $(25) \subseteq \mathfrak{m}_{\mathbb{Z}_5}$, normalizes via
`exists_primitive_rescale_fractionalGma` to $\mathbb{Z}_5$ while preserving $(25)$, and embeds
`padicFiveRibetGroup` into `GmaTwoBlock` with injective `gmaDualToGroupH1` and a nonzero class in
`groupCohomology.H1`. -/
theorem padicFive_fractionalGma_h1_witness :
    let B₅ := principalFracSubmodule ℤ_[5] (5 : ℚ_[5])
    let h55 : (5 : ℚ_[5]) * 5 = algebraMap ℤ_[5] ℚ_[5] (5 * 5) :=
      (congrArg₂ (· * ·) (map_ofNat (algebraMap ℤ_[5] ℚ_[5]) 5).symm
        (map_ofNat (algebraMap ℤ_[5] ℚ_[5]) 5).symm).trans
        (map_mul (algebraMap ℤ_[5] ℚ_[5]) 5 5).symm
    let hBC₅ := isIntegralFractionalPair_principal h55
    let P₅ := fractionalGmaPairing hBC₅
    totalReducibilityIdeal P₅ = Ideal.span {(25 : ℤ_[5])} ∧
      (∃ hP₅ : totalReducibilityIdeal P₅ ≤ IsLocalRing.maximalIdeal ℤ_[5],
        ∃ ρ₅ : padicFiveRibetGroup →* (GmaTwoBlock P₅)ˣ,
          Function.Injective (gmaDualToGroupH1 P₅ hP₅ ρ₅) ∧
          ∃ f : ↥B₅ →ₗ[ℤ_[5]] IsLocalRing.ResidueField ℤ_[5],
            gmaDualToGroupH1 P₅ hP₅ ρ₅ f ≠ 0 ∧
            gmaDualToCharExtOneSpace P₅ hP₅ ρ₅ f ≠ 0) ∧
      ∃ m : ℤ,
        (((algebraMap ℤ_[5] ℚ_[5] 5) ^ m) • B₅) = integralSubmodule ℤ_[5] ℚ_[5] ∧
        totalReducibilityIdeal
          (fractionalGmaPairing (hBC₅.zpow_uniformizer irreducible_five_padicInt m)) =
          Ideal.span {(25 : ℤ_[5])} := by
  intro B₅ h55 hBC₅ P₅
  have htot25 : totalReducibilityIdeal P₅ = Ideal.span {(25 : ℤ_[5])} := by
    apply le_antisymm
    · rw [totalReducibilityIdeal_le_iff]
      intro b c
      rcases mem_principalFracSubmodule_iff.mp b.2 with ⟨r₁, hr₁⟩
      rcases mem_principalFracSubmodule_iff.mp c.2 with ⟨r₂, hr₂⟩
      have hmul : algebraMap ℤ_[5] ℚ_[5] (P₅.mulBC b c) =
          algebraMap ℤ_[5] ℚ_[5] (25 * (r₁ * r₂)) := by
        rw [algebraMap_fractionalGmaPairing_mulBC, ← hr₁, ← hr₂, map_mul, map_mul, map_ofNat]
        ring
      rw [IsFractionRing.injective ℤ_[5] ℚ_[5] hmul]
      exact Ideal.mem_span_singleton.mpr ⟨r₁ * r₂, rfl⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      let b₅ : ↥B₅ := ⟨5, mem_principalFracSubmodule_iff.mpr ⟨1, by simp⟩⟩
      have h55_25 : (5 : ℚ_[5]) * 5 = algebraMap ℤ_[5] ℚ_[5] 25 := by
        rw [map_ofNat]
        norm_num
      have hmul25 : P₅.mulBC b₅ b₅ = 25 :=
        IsFractionRing.injective ℤ_[5] ℚ_[5]
          ((algebraMap_fractionalGmaPairing_mulBC hBC₅ b₅ b₅).trans h55_25)
      rw [← hmul25]
      exact mulBC_mem_totalReducibilityIdeal P₅ b₅ b₅
  have hP₅ : totalReducibilityIdeal P₅ ≤ IsLocalRing.maximalIdeal ℤ_[5] := by
    rw [htot25, irreducible_five_padicInt.maximalIdeal_eq, Ideal.span_singleton_le_iff_mem,
      Ideal.mem_span_singleton]
    exact ⟨5, by norm_num⟩
  let k₅ := IsLocalRing.ResidueField ℤ_[5]
  let res : ℤ_[5] →+* k₅ := IsLocalRing.residue ℤ_[5]
  have hres5 : res 5 = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, irreducible_five_padicInt.maximalIdeal_eq]
    exact Ideal.mem_span_singleton_self (5 : ℤ_[5])
  let diagHom : (k₅ˣ × k₅ˣ) →* Matrix.GeneralLinearGroup (Fin 2) k₅ :=
    { toFun := fun p =>
        { val := Matrix.of ![![(p.1 : k₅), 0], ![0, (p.2 : k₅)]]
          inv := Matrix.of ![![(↑p.1⁻¹ : k₅), 0], ![0, (↑p.2⁻¹ : k₅)]]
          val_inv := by
            rw [Matrix.mul_fin_two]
            simp [Matrix.one_fin_two]
          inv_val := by
            rw [Matrix.mul_fin_two]
            simp [Matrix.one_fin_two] }
      map_one' := Units.ext (by simp [Matrix.one_fin_two])
      map_mul' := fun p q => Units.ext (by
        change Matrix.of ![![((p * q).1 : k₅), 0], ![0, ((p * q).2 : k₅)]] =
          Matrix.of ![![(p.1 : k₅), 0], ![0, (p.2 : k₅)]] *
            Matrix.of ![![(q.1 : k₅), 0], ![0, (q.2 : k₅)]]
        rw [Matrix.mul_fin_two]
        simp) }
  have hsub_diag : padicFiveRibetGroup ≤ diagHom.range.comap (mapGLHom res) := by
    apply (Subgroup.closure_le _).mpr
    rintro x (rfl | rfl)
    · refine ⟨(1, -1), Units.ext ?_⟩
      rw [coe_mapGLHom_apply, coe_padicFiveMatA]
      ext i j
      fin_cases i
      · fin_cases j
        · simp [diagHom]
        · simp [diagHom]
      · fin_cases j
        · simp [diagHom]
        · simp [diagHom]
    · refine ⟨(1, 1), Units.ext ?_⟩
      have hres26 : res 26 = 1 := by
        have h26 : (26 : ℤ_[5]) = 1 + 5 * 5 := by norm_num
        rw [h26, map_add, map_one, map_mul, hres5, mul_zero, add_zero]
      rw [coe_mapGLHom_apply, coe_padicFiveMatB]
      ext i j
      fin_cases i
      · fin_cases j
        · simp [diagHom]
        · exact hres5.symm
      · fin_cases j
        · exact hres5.symm
        · exact hres26.symm
  have hmem_B₅ : ∀ z : ℤ_[5], res z = 0 → algebraMap ℤ_[5] ℚ_[5] z ∈ B₅ := fun z hz => by
    have hm := (IsLocalRing.residue_eq_zero_iff _).mp hz
    rw [irreducible_five_padicInt.maximalIdeal_eq, Ideal.mem_span_singleton] at hm
    rcases hm with ⟨q, rfl⟩
    refine mem_principalFracSubmodule_iff.mpr ⟨q, ?_⟩
    rw [map_mul, map_ofNat]
    ring
  have hoff0 : ∀ g : padicFiveRibetGroup,
      res ((g.1 : Matrix (Fin 2) (Fin 2) ℤ_[5]) 0 1) = 0 ∧
        res ((g.1 : Matrix (Fin 2) (Fin 2) ℤ_[5]) 1 0) = 0 := fun g => by
    rcases hsub_diag g.2 with ⟨p, hp⟩
    have hmat := congrArg
      (fun M : Matrix.GeneralLinearGroup (Fin 2) k₅ => (M : Matrix (Fin 2) (Fin 2) k₅)) hp.symm
    exact ⟨by simpa [diagHom, coe_mapGLHom_apply] using congrArg (fun M => M 0 1) hmat,
      by simpa [diagHom, coe_mapGLHom_apply] using congrArg (fun M => M 1 0) hmat⟩
  let toGmaElem : padicFiveRibetGroup → GmaTwoBlock P₅ := fun g =>
    { a := (g.1 : Matrix (Fin 2) (Fin 2) ℤ_[5]) 0 0
      b := ⟨algebraMap ℤ_[5] ℚ_[5] ((g.1 : Matrix (Fin 2) (Fin 2) ℤ_[5]) 0 1),
        hmem_B₅ _ (hoff0 g).1⟩
      c := ⟨algebraMap ℤ_[5] ℚ_[5] ((g.1 : Matrix (Fin 2) (Fin 2) ℤ_[5]) 1 0),
        hmem_B₅ _ (hoff0 g).2⟩
      d := (g.1 : Matrix (Fin 2) (Fin 2) ℤ_[5]) 1 1 }
  have htoGma_mat : ∀ g : padicFiveRibetGroup,
      fractionalGmaToMatrix hBC₅ (toGmaElem g) =
        (algebraMap ℤ_[5] ℚ_[5]).mapMatrix (g.1 : Matrix (Fin 2) (Fin 2) ℤ_[5]) := fun _ => by
    ext i j
    fin_cases i
    · fin_cases j
      · rfl
      · rfl
    · fin_cases j
      · rfl
      · rfl
  have htoGma_one : toGmaElem 1 = 1 :=
    fractionalGmaToMatrix_injective hBC₅ (by
      rw [htoGma_mat 1, map_one, Submonoid.coe_one, coe_one_gl_fin_two]
      ext i j
      fin_cases i
      · fin_cases j
        · simp
        · simp
      · fin_cases j
        · simp
        · simp)
  have htoGma_mul : ∀ g h : padicFiveRibetGroup,
      toGmaElem (g * h) = toGmaElem g * toGmaElem h := fun g h =>
    fractionalGmaToMatrix_injective hBC₅ (by
      rw [map_mul, htoGma_mat, htoGma_mat, htoGma_mat, Subgroup.coe_mul, Units.val_mul,
        ← map_mul ((algebraMap ℤ_[5] ℚ_[5]).mapMatrix)])
  let ρ₅ : padicFiveRibetGroup →* (GmaTwoBlock P₅)ˣ :=
    { toFun := fun g =>
        { val := toGmaElem g
          inv := toGmaElem g⁻¹
          val_inv := by rw [← htoGma_mul, mul_inv_cancel, htoGma_one]
          inv_val := by rw [← htoGma_mul, inv_mul_cancel, htoGma_one] }
      map_one' := Units.ext htoGma_one
      map_mul' := fun g h => Units.ext (htoGma_mul g h) }
  let gA : padicFiveRibetGroup := ⟨padicFiveMatA, Subgroup.subset_closure (by simp)⟩
  let gB : padicFiveRibetGroup := ⟨padicFiveMatB, Subgroup.subset_closure (by simp)⟩
  have hχ_gA : residualCharFirst P₅ hP₅ ρ₅ gA ≠ residualCharSecond P₅ hP₅ ρ₅ gA := fun heq => by
    have hval := congrArg Units.val heq
    change res ((padicFiveMatA : Matrix (Fin 2) (Fin 2) ℤ_[5]) 0 0) =
      res ((padicFiveMatA : Matrix (Fin 2) (Fin 2) ℤ_[5]) 1 1) at hval
    rw [coe_padicFiveMatA] at hval
    have hval' : res 1 = -res 1 := by
      simpa using hval
    have h2_zero : res 2 = 0 := by
      have h2 : (2 : ℤ_[5]) = 1 + 1 := by norm_num
      rw [h2, map_add]
      linear_combination hval'
    have hm := (IsLocalRing.residue_eq_zero_iff _).mp h2_zero
    rw [irreducible_five_padicInt.maximalIdeal_eq, Ideal.mem_span_singleton] at hm
    rcases hm with ⟨u, hu⟩
    have h1 : (5 : ℤ_[5]) * (1 - 2 * u) = 1 := by linear_combination 2 * hu
    exact irreducible_five_padicInt.not_isUnit
      ⟨⟨5, 1 - 2 * u, h1, mul_comm (5 : ℤ_[5]) _ ▸ h1⟩, rfl⟩
  have hb_gA : (ρ₅ gA).1.b = 0 := Subtype.ext (by
    change algebraMap ℤ_[5] ℚ_[5] ((padicFiveMatA : Matrix (Fin 2) (Fin 2) ℤ_[5]) 0 1) = 0
    rw [coe_padicFiveMatA]
    simp)
  have hspan_B₅ : Submodule.span ℤ_[5] (Set.range (fun g : padicFiveRibetGroup => (ρ₅ g).1.b)) =
      ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, hy⟩ _
    rcases mem_principalFracSubmodule_iff.mp hy with ⟨r, rfl⟩
    have h01 : (padicFiveMatB : Matrix (Fin 2) (Fin 2) ℤ_[5]) 0 1 = 5 := by
      rw [coe_padicFiveMatB]
      rfl
    have hgb_eq : (⟨algebraMap ℤ_[5] ℚ_[5] r * 5, hy⟩ : ↥B₅) = r • (ρ₅ gB).1.b := Subtype.ext (by
      change algebraMap ℤ_[5] ℚ_[5] r * 5 =
        r • algebraMap ℤ_[5] ℚ_[5] ((padicFiveMatB : Matrix (Fin 2) (Fin 2) ℤ_[5]) 0 1)
      rw [h01, Algebra.smul_def, map_ofNat])
    rw [hgb_eq]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨gB, rfl⟩)
  have hB₅_full : IsFullDvrLattice ℚ_[5] B₅ := by
    have hB₅_eq : B₅ = (uniformizerUnit ℚ_[5] irreducible_five_padicInt) •
        integralSubmodule ℤ_[5] ℚ_[5] := by
      ext y
      change y ∈ principalFracSubmodule ℤ_[5] (5 : ℚ_[5]) ↔ _
      rw [mem_principalFracSubmodule_iff]
      refine ⟨fun ⟨r, hr⟩ => ?_, fun hy => ?_⟩
      · refine (Submodule.mem_smul_pointwise_iff_exists y
          (uniformizerUnit ℚ_[5] irreducible_five_padicInt)
          (integralSubmodule ℤ_[5] ℚ_[5])).mpr ⟨algebraMap ℤ_[5] ℚ_[5] r, ⟨r, rfl⟩, ?_⟩
        rw [Units.smul_def, coe_uniformizerUnit, smul_eq_mul, map_ofNat, mul_comm, hr]
      · rcases (Submodule.mem_smul_pointwise_iff_exists y
          (uniformizerUnit ℚ_[5] irreducible_five_padicInt)
          (integralSubmodule ℤ_[5] ℚ_[5])).mp hy with ⟨_, ⟨r, rfl⟩, hr⟩
        refine ⟨r, ?_⟩
        rw [← hr, Units.smul_def, coe_uniformizerUnit, smul_eq_mul, map_ofNat, mul_comm]
    rw [hB₅_eq]
    exact (isFullDvrLattice_integralSubmodule ℤ_[5] ℚ_[5]).units_smul _
  have _ : Module.Finite ℤ_[5] ↥B₅ := hB₅_full.finite
  have _ : Nontrivial ↥B₅ := Submodule.nontrivial_iff_ne_bot.mpr hB₅_full.ne_bot
  obtain ⟨f, hf_h1, _⟩ :=
    exists_gmaDualToGroupH1_ne_zero_of_fg_nontrivial P₅ hP₅ ρ₅ hχ_gA hb_gA hspan_B₅
  have hf_ext : gmaDualToCharExtOneSpace P₅ hP₅ ρ₅ f ≠ 0 := fun h0 => by
    rw [gmaDualToGroupH1_apply, h0, map_zero] at hf_h1
    exact hf_h1 rfl
  obtain ⟨m, hm_norm, hm_tot⟩ :=
    exists_primitive_rescale_fractionalGma irreducible_five_padicInt hB₅_full hBC₅
  exact ⟨htot25,
    ⟨hP₅, ρ₅, gmaDualToGroupH1_injective P₅ hP₅ ρ₅ hχ_gA hb_gA hspan_B₅, f, hf_h1, hf_ext⟩,
    m, hm_norm, hm_tot.trans htot25⟩

/-- **Unified Three-Hypothesis Sharpness Theorem** (`ribet_gma_threefold_sharpness_summary`):
Packages all three independent hypothesis-sharpness counterexamples across Ribet's lattice method
and Bellaïche–Chenevier's multi-block GMA cocycle theory:
1. *Necessity of generic irreducibility over $K$* (`sharpness_reducible_every_lattice_ext_zero`),
2. *Necessity of adic completeness of $R$* (`every_locFive_lattice_ext_subsingleton`,
   `not_isAdicComplete_locFiveInt`, and vanishing of both Mathlib `groupCohomology.H1` spaces), and
3. *Necessity of intermediate cross-product quotient in multi-block GMAs*
   (`not_mem_charExtCocycle_heisenberg_entry02` and
   `offDiagCrossSubmodule_upperTri_fin3_eq_top`). -/
theorem ribet_gma_threefold_sharpness_summary :
    (¬ IsIrreducibleRep
        (matGLToLinRep ((mapGLHom (algebraMap ℤ_[5] ℚ_[5])).comp diagTwoPadicFiveRep)) ∧
      ∀ (L' : Submodule ℤ_[5] (Fin 2 → ℤ_[5]))
        (hL' : IsGStable (matGLToLinRep diagTwoPadicFiveRep) L')
        (K_sub : Submodule ℤ_[5] (L' ⧸ ((5 : ℤ_[5]) • (⊤ : Submodule ℤ_[5] L'))))
        (hK : IsGStable (modUniformizerRep (5 : ℤ_[5])
          (subrepOfStable (matGLToLinRep diagTwoPadicFiveRep) L' hL')) K_sub),
        Subsingleton (ExtOneSpace ℤ_[5] (Multiplicative (ZMod 2))
          (subrepOfStable (modUniformizerRep (5 : ℤ_[5])
            (subrepOfStable (matGLToLinRep diagTwoPadicFiveRep) L' hL')) K_sub hK)
          (quotRepOfStable (modUniformizerRep (5 : ℤ_[5])
            (subrepOfStable (matGLToLinRep diagTwoPadicFiveRep) L' hL')) K_sub hK))) ∧
    (¬ IsAdicComplete (IsLocalRing.maximalIdeal LocFiveInt) LocFiveInt ∧
      IsIrreducibleRep (matGLToLinRep ((mapGLHom (algebraMap ℤ ℚ)).comp rotFourRepInt)) ∧
      rotCharTwo ≠ rotCharThree ∧
      Subsingleton (groupCohomology.H1 (charTwistRep rotCharTwo rotCharThree)) ∧
      Subsingleton (groupCohomology.H1 (charTwistRep rotCharThree rotCharTwo)) ∧
      ∀ (L' : Submodule LocFiveInt (Fin 2 → LocFiveInt))
        (hL' : IsGStable
          (matGLToLinRep ((mapGLHom (algebraMap ℤ LocFiveInt)).comp rotFourRepInt)) L')
        (K_sub : Submodule LocFiveInt
          (L' ⧸ (locFiveUniformizer • (⊤ : Submodule LocFiveInt L'))))
        (hK : IsGStable (modUniformizerRep locFiveUniformizer
          (subrepOfStable
            (matGLToLinRep ((mapGLHom (algebraMap ℤ LocFiveInt)).comp rotFourRepInt)) L' hL'))
          K_sub),
        Subsingleton (ExtOneSpace LocFiveInt (Multiplicative (ZMod 4))
          (subrepOfStable (modUniformizerRep locFiveUniformizer
            (subrepOfStable
              (matGLToLinRep ((mapGLHom (algebraMap ℤ LocFiveInt)).comp rotFourRepInt)) L' hL'))
            K_sub hK)
          (quotRepOfStable (modUniformizerRep locFiveUniformizer
            (subrepOfStable
              (matGLToLinRep ((mapGLHom (algebraMap ℤ LocFiveInt)).comp rotFourRepInt)) L' hL'))
            K_sub hK))) ∧
    (∀ (K : Type*) [Field K],
      let P := upperTriMultiGmaPairing K 3
      let hP : multiTotalReducibilityIdeal P ≤ IsLocalRing.maximalIdeal K :=
        (multiTotalReducibilityIdeal_upperTri K 3).trans_le bot_le
      let ρ := MonoidHom.id (MultiBlockGma P)ˣ
      offDiagCrossSubmodule P (0 : Fin 3) (2 : Fin 3) = ⊤ ∧
      (fun g : (MultiBlockGma P)ˣ =>
        IsLocalRing.residue K (g.1.entry (0 : Fin 3) (2 : Fin 3) ⟨Fin.zero_le 2⟩)) ∉
        CharExtCocycle (IsLocalRing.ResidueField K) (MultiBlockGma P)ˣ
          (multiResidualChar P hP ρ (0 : Fin 3))
          (multiResidualChar P hP ρ (2 : Fin 3))) := by
  refine ⟨⟨sharpness_reducible_padicFive_all_split.{0, 0}.1,
      sharpness_reducible_every_lattice_ext_zero⟩, ?_, ?_⟩
  · obtain ⟨_, hχ_ne, _, hsub₁, hsub₂⟩ := incomplete_dvr_rotFour_counterexample
    refine ⟨not_isAdicComplete_locFiveInt, isIrreducibleRep_ratRotFour, hχ_ne,
      (charExtOneEquivH1 rotCharTwo rotCharThree).symm.toEquiv.subsingleton,
      (charExtOneEquivH1 rotCharThree rotCharTwo).symm.toEquiv.subsingleton,
      every_locFive_lattice_ext_subsingleton⟩
  · intro K _ P hP ρ
    exact ⟨offDiagCrossSubmodule_upperTri_fin3_eq_top K,
      not_mem_charExtCocycle_heisenberg_entry02 K⟩

end JointWitnessesAndSharpness

/-! ### 5. End-to-End Ihara–Wiles–Ribet Congruence and Level-Lowering Synthesis -/

section IharaRibetLevelLoweringSynthesis

universe u

open ModularityLifting.IharaCongruence
open ModularityLifting.IharaCongruence.CongruenceAmalgam
open ModularityLifting.IharaCongruence.CongruenceModule
open ModularityLifting.IharaCongruence.GorensteinAlgebra
open ModularityLifting.IharaCongruence.SemidirectCocycle

/-- **End-to-End Ihara–Wiles–Ribet Congruence and Complete-DVR Level-Lowering Synthesis**:
Over an adically complete DVR $R$ with uniformizer $\varpi$, fraction field $K$, and residue field
$k$, combining coprime level-$N$ Hecke-localized Ihara cohomology injectivity at $(N, \ell)$
($\gcd(N, \ell) = 1$) on a symmetric Gorenstein split Hecke algebra $(G_{\mathrm{gor}}, S)$ with a
generically irreducible Galois representation $\rho : \Gamma \to \mathrm{GL}_2(K)$ whose initial
full $R$-lattice $L_0$ splits modulo $\varpi$ into congruent characters $\chi_1 \oplus \chi_2$
simultaneously yields:
1. Mod-$\varpi$ injectivity of the cohomological degeneracy lattice map $\iota$ and principal
   Gorenstein $\eta$-ideal generation $\eta_S = (p_R(t_\pi))$,
2. Uniformizer congruence divisibility $\varpi \mid p_R(t_\pi)$ and nontriviality of the congruence
   quotient $R / \eta_S$, and
3. Full free rank-$2$ $\Gamma$-stable DVR sublattices $L_{12}, L_{21} \subseteq K^2$ realizing
   nonzero classes in both `groupCohomology.H1 (charTwistRep χ₁ χ₂)` and
   `groupCohomology.H1 (charTwistRep χ₂ χ₁)`. -/
theorem ihara_ribet_complete_dvr_level_lowering_synthesis
    {R K Γ : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Group Γ]
    {M T₀ T T_new L_old L_new : Type*}
    [AddCommGroup M] [Module R M] [CommRing T₀]
    [CommRing T] [CommRing T_new] [Algebra R T] [Algebra R T_new]
    [AddCommGroup L_old] [Module R L_old]
    [AddCommGroup L_new] [Module R L_new] [Module.Finite R L_new] [Module.Free R L_new]
    [Module T L_new]
    {N ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hcop : Nat.Coprime N ℓ)
    {ϖ : R} (hϖ : Irreducible ϖ)
    (G_gor : SymmetricGorensteinAlgebra R T)
    (S₀ : Submonoid T₀)
    [DistribMulAction ↥(Gamma1ZInv N ℓ) M] [SMulCommClass ↥(Gamma1ZInv N ℓ) R M]
    [DistribMulAction ↥(CongruenceSubgroup.Gamma1 N) M]
    [SMulCommClass ↥(CongruenceSubgroup.Gamma1 N) R M]
    [DistribMulAction ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) M]
    [SMulCommClass ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) R M]
    [CompatibleAction M (gamma1StdEmb N ℓ)] [CompatibleAction M (gamma1ConjEmb N ℓ)]
    [CompatibleAction M (gamma1InfIncl N ℓ)] [CompatibleAction M (gamma1SwapHom N ℓ hcop)]
    [Module T₀ (CohomologyH1 R ↥(Gamma1ZInv N ℓ) M)]
    [Module T₀ (CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N) M)]
    [Module T₀ (CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) M)]
    (hT_std : ∀ (t : T₀) (z : CohomologyH1 R ↥(Gamma1ZInv N ℓ) M),
      resH1 (gamma1StdEmb N ℓ) (t • z) = t • resH1 (gamma1StdEmb N ℓ) z)
    (hT_conj : ∀ (t : T₀) (z : CohomologyH1 R ↥(Gamma1ZInv N ℓ) M),
      resH1 (gamma1ConjEmb N ℓ) (t • z) = t • resH1 (gamma1ConjEmb N ℓ) z)
    (hT_inf : ∀ (t : T₀) (x : CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N) M),
      resH1 (gamma1InfIncl N ℓ) (t • x) = t • resH1 (gamma1InfIncl N ℓ) x)
    (hT_swap : ∀ (t : T₀) (x : CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N) M),
      resH1 (gamma1SwapHom N ℓ hcop) (t • x) = t • resH1 (gamma1SwapHom N ℓ hcop) x)
    {Loc₁ Loc₂ : Type*} [AddCommGroup Loc₁] [Module T₀ Loc₁] [AddCommGroup Loc₂] [Module T₀ Loc₂]
    (f₁ : CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N) M ×
      CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N) M →ₗ[T₀] Loc₁) [IsLocalizedModule S₀ f₁]
    (f₂ : CohomologyH1 R ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) M →ₗ[T₀]
      Loc₂) [IsLocalizedModule S₀ f₂]
    {η_q : T₀} (hηS : η_q ∈ S₀)
    (hann : ∀ z : CohomologyH1 R ↥(Gamma1ZInv N ℓ) M, η_q • z = 0)
    {ι : L_old × L_old →ₗ[R] L_new} (hι : Function.Injective ι)
    {e_old : QuotSMulTop ϖ (L_old × L_old) → Loc₁} (he_old : Function.Injective e_old)
    (j_new : QuotSMulTop ϖ L_new → Loc₂)
    (hcompat : ∀ q : QuotSMulTop ϖ (L_old × L_old),
      j_new (QuotSMulTop.map ϖ ι q) =
        IsLocalizedModule.map S₀ f₁ f₂ (gamma1HeckeDegeneracyMap N ℓ hcop hT_inf hT_swap)
          (e_old q))
    (S_pair : SplitHeckePair R T R T_new)
    (hAnn : (S_pair.rightPureIdeal : Submodule T_new T_new).annihilator = ⊥)
    {pairing : L_new →ₗ[R] L_new →ₗ[R] R} (hbij : Function.Bijective pairing)
    (hadj : ∀ (t : T) (x y : L_new), pairing (t • x) y = pairing x (t • y))
    (h_new : ∀ (t : T) (y : L_new), S_pair.projRight t = 0 → t • y ∈ LinearMap.range ι)
    {v₀ : L_old × L_old} (hv₀ : (Submodule.Quotient.mk v₀ : QuotSMulTop ϖ (L_old × L_old)) ≠ 0)
    (heig : ∀ t : T, t • ι v₀ = S_pair.projLeft t • ι v₀)
    (h_pair_old : ∀ x : L_old × L_old, pairing (ι v₀) (ι x) ∈ Ideal.span {ϖ})
    (ρ : Γ →* Matrix.GeneralLinearGroup (Fin 2) K)
    (hirr : IsIrreducibleRep (matGLToLinRep ρ))
    (L₀ : GStableDvrLattice R K (matGLToLinRep ρ))
    (χ₁ χ₂ : Γ →* (IsLocalRing.ResidueField R)ˣ)
    (Ψ₀ : (↥L₀.carrier ⧸ (ϖ • (⊤ : Submodule R ↥L₀.carrier))) ≃ₗ[R]
      (IsLocalRing.ResidueField R × IsLocalRing.ResidueField R))
    (hΨ₀ : ∀ g : Γ, ∀ q, Ψ₀ (L₀.residualEnd ϖ g q) =
      ((χ₁ g : IsLocalRing.ResidueField R) * (Ψ₀ q).1,
        (χ₂ g : IsLocalRing.ResidueField R) * (Ψ₀ q).2)) :
    Function.Injective (QuotSMulTop.map ϖ ι) ∧
      S_pair.toAugmentedAlgebra.etaIdeal =
        Ideal.span {S_pair.projLeft (G_gor.dualGen S_pair.toAugmentedAlgebra)} ∧
      ϖ ∣ S_pair.projLeft (G_gor.dualGen S_pair.toAugmentedAlgebra) ∧
      Nontrivial S_pair.toAugmentedAlgebra.CongruenceQuotient ∧
      (∃ (L₁₂ : GStableDvrLattice R K (matGLToLinRep ρ))
          (c₁₂ : CharExtCocycle (IsLocalRing.ResidueField R) Γ χ₁ χ₂),
        Nonempty (Module.Basis (Fin 2) R ↥L₁₂.carrier) ∧
        charExtOneEquivH1 χ₁ χ₂ (charExtOneClass c₁₂) ≠ 0) ∧
      (∃ (L₂₁ : GStableDvrLattice R K (matGLToLinRep ρ))
          (c₂₁ : CharExtCocycle (IsLocalRing.ResidueField R) Γ χ₂ χ₁),
        Nonempty (Module.Basis (Fin 2) R ↥L₂₁.carrier) ∧
        charExtOneEquivH1 χ₂ χ₁ (charExtOneClass c₂₁) ≠ 0) := by
  have hihara := ihara_level_raising_congruence_bridge hℓ hcop hϖ S₀
    hT_std hT_conj hT_inf hT_swap f₁ f₂ hηS hann hι he_old j_new hcompat S_pair hAnn hbij hadj
    h_new hv₀ heig h_pair_old
  have hgor := ihara_gorenstein_eta_divisibility_bridge hℓ hcop hϖ G_gor S₀
    hT_std hT_conj hT_inf hT_swap f₁ f₂ hηS hann hι he_old j_new hcompat S_pair hAnn hbij hadj
    h_new hv₀ heig h_pair_old
  obtain ⟨_, _, ⟨L₁₂, c₁₂, hb₁₂, hh₁₂, _⟩, ⟨L₂₁, c₂₁, hb₂₁, hh₂₁, _⟩⟩ :=
    ribet_complete_dvr_dual_h1_synthesis hϖ ρ hirr L₀ χ₁ χ₂ Ψ₀ hΨ₀
  exact ⟨hihara.1, hgor.1, hgor.2, hihara.2.2.2.2.1,
    ⟨L₁₂, c₁₂, hb₁₂, hh₁₂⟩, ⟨L₂₁, c₂₁, hb₂₁, hh₂₁⟩⟩

/-- **Unconditional Joint $p$-adic Ihara–Wiles Congruence and Ribet Dual-Lattice Witness**:
Combines the unconditional $\Gamma_1(5, \mathbb{Z}[1/3])$ Gorenstein congruence bridge and
fractional Iwahori GMA `groupCohomology.H1` witness over $\mathbb{Z}_3$ with the unconditional
$5$-adic irreducible subgroup `padicFiveRibetGroup` realizing both dual non-split residual
extension spaces in `groupCohomology.H1`. -/
theorem ihara_ribet_padic_joint_witness :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let S₃ := congruenceHeckePair ℤ_[3] (3 : ℤ_[3])
    let h13 : (1 : ℚ_[3]) * 3 = algebraMap ℤ_[3] ℚ_[3] 3 :=
      (one_mul (3 : ℚ_[3])).trans (map_ofNat (algebraMap ℤ_[3] ℚ_[3]) 3).symm
    let P₃ := fractionalGmaPairing (isIntegralFractionalPair_principal h13)
    (∃ G₃ : SymmetricGorensteinAlgebra ℤ_[3] (congruenceSubalgebra ℤ_[3] (3 : ℤ_[3])),
      S₃.toAugmentedAlgebra.etaIdeal =
          Ideal.span {S₃.projLeft (G₃.dualGen S₃.toAugmentedAlgebra)} ∧
        (3 : ℤ_[3]) ∣ S₃.projLeft (G₃.dualGen S₃.toAugmentedAlgebra) ∧
        Nontrivial S₃.toAugmentedAlgebra.CongruenceQuotient) ∧
      (totalReducibilityIdeal P₃ = Ideal.span {(3 : ℤ_[3])} ∧
        ∃ hP₃ : totalReducibilityIdeal P₃ ≤ IsLocalRing.maximalIdeal ℤ_[3],
          Function.Injective (gmaDualToGroupH1 P₃ hP₃ (MonoidHom.id (GmaTwoBlock P₃)ˣ)) ∧
          ∃ f : ↥(principalFracSubmodule ℤ_[3] (1 : ℚ_[3])) →ₗ[ℤ_[3]]
              IsLocalRing.ResidueField ℤ_[3],
            gmaDualToGroupH1 P₃ hP₃ (MonoidHom.id (GmaTwoBlock P₃)ˣ) f ≠ 0) ∧
      (Nontrivial (groupCohomology.H1
          (charTwistRep (1 : padicFiveRibetGroup →* (IsLocalRing.ResidueField ℤ_[5])ˣ)
            padicFiveResDetChar)) ∧
        Nontrivial (groupCohomology.H1
          (charTwistRep padicFiveResDetChar
            (1 : padicFiveRibetGroup →* (IsLocalRing.ResidueField ℤ_[5])ˣ)))) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨G₃, heta₃, hdvd₃, hnt₃, _, _⟩ := padicThree_ihara_congruence_bridge_witness
  obtain ⟨htot₃, ⟨hP₃, hinj₃, f₃, hf₃, _⟩, _⟩ := padicThree_fractionalGma_and_groupH1_witness
  obtain ⟨_, hnt₅_12, hnt₅_21⟩ := padicFive_complete_dvr_synthesis_witness
  exact ⟨⟨G₃, heta₃, hdvd₃, hnt₃⟩, ⟨htot₃, hP₃, hinj₃, f₃, hf₃⟩, ⟨hnt₅_12, hnt₅_21⟩⟩

end IharaRibetLevelLoweringSynthesis

end ModularityLifting.RibetLattice
