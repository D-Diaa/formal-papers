module

public import
  PaperLib.NumberTheory.GaloisRepresentations.AuxiliaryPrimeSystem.ChebotarevPrimeSieving
public import
  PaperLib.NumberTheory.GaloisRepresentations.AuxiliaryPrimeSystem.CocyclesBigImage
public import
  PaperLib.NumberTheory.GaloisRepresentations.AuxiliaryPrimeSystem.GreenbergWilesDuality
public import
  PaperLib.NumberTheory.GaloisRepresentations.AuxiliaryPrimeSystem.TraceZeroAdjoint
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.NormNum.Prime

/-!
# Taylor–Wiles Auxiliary Prime Systems and Dual-Selmer Obstruction Killing

This module synthesizes the algebra, group cohomology, Poitou–Tate global-local duality, and
Chebotarev auxiliary-prime sieving theory of the Taylor–Wiles patching method for two-dimensional
Galois representations across all four Stage-1 sub-pillars:

1. **Residual Adjoint-Cohomology-Chebotarev Bridge**: `traceZeroEquivTracelessMatTwo`,
   `isIrreducibleRep_adZeroTwisted` ($(2 : k) \neq 0$), `h1_gl2_prod_adZeroTwisted_subsingleton`
   ($p \ge 5$), `resToHom_injective_of_surjective_gl2_prod`, `bigImageChebotarevCandidateSpace`.
2. **Cyclotomic Infinitude & `TaylorWilesSelmerSpace`**: `exists_gt_isTaylorWilesPrimeMod`,
   `exists_tw_prime_inertia_surjection_gt`, `TaylorWilesSelmerSpace`,
   `relaxedDualSelmerEquivStrict`.
3. **Auxiliary Prime Existence, $g = r$ Coincidence, Irredundancy & Towers**:
   `exists_taylor_wiles_auxiliary_prime_set`, `exists_balanced_taylor_wiles_auxiliary_prime_set`,
   `relaxedDualSelmer_erase_finrank_eq_one`, `cannot_kill_relaxedDualSelmer_of_card_lt`,
   `TaylorWilesLevelSpace`, `killingWindowComplex`, `exists_taylor_wiles_patching_prime_tower`.
4. **Concrete Witnesses ($p = 5, 7, 3$) & Sharpness Counterexamples**: unconditional witnesses at
   $(5, 2, 2)$, $(7, 1, 1)$, $(3, 1, 1)$, level towers over $\mathbb{F}_5, \mathbb{F}_7$, and
   sharpness counterexamples for big image, Frobenius regularity, congruence, and minimal $|Q| = r$.

## References

- R. Taylor and A. Wiles (1995), *Ring-theoretic properties of certain Hecke algebras*,
  Ann. of Math. 141, 553–572, Section 1 (Proposition 4 and Lemma 3).
- F. Diamond (1997), *The Taylor-Wiles method for modules*, Invent. Math. 128, 379–391, Section 3.
- A. Wiles (1995), *Modular elliptic curves and Fermat's Last Theorem*,
  Ann. of Math. 141, 443–551, Section 1 (Proposition 1.6 and Lemma 1.12).
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.AuxiliaryPrimeSystem
open scoped NumberTheory.GaloisRepresentations.AuxiliaryPrimeSystem.TraceZeroAdjoint
open scoped NumberTheory.GaloisRepresentations.AuxiliaryPrimeSystem.GreenbergWilesDuality
open scoped
  NumberTheory.GaloisRepresentations.AuxiliaryPrimeSystem.GreenbergWilesDuality.LocalTatePairing
open scoped NumberTheory.GaloisRepresentations.AuxiliaryPrimeSystem.CocyclesBigImage
open scoped NumberTheory.GaloisRepresentations.AuxiliaryPrimeSystem.ChebotarevPrimeSieving

/-! ### Part 1: Unified Residual Adjoint-Cohomology-Chebotarev Bridge -/

section AdjointCohomologyBridge

/-- Canonical $k$-linear isomorphism identifying `TraceZeroAdjoint.traceZeroSubmodule k` and
`CocyclesBigImage.TracelessMatTwo k` (`\label{def:aps-adjoint-traceless-bridge}`). -/
def traceZeroEquivTracelessMatTwo (k : Type*) [Field k] :
    TraceZeroAdjoint.traceZeroSubmodule k ≃ₗ[k] CocyclesBigImage.TracelessMatTwo k where
  toFun X := ⟨X.1, CocyclesBigImage.mem_tracelessMatTwo_iff.mpr
    ((TraceZeroAdjoint.mem_traceZeroSubmodule_iff X.1).mp X.2)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun Y := ⟨Y.1, (TraceZeroAdjoint.mem_traceZeroSubmodule_iff Y.1).mpr
    (CocyclesBigImage.mem_tracelessMatTwo_iff.mp Y.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[scoped simp] theorem coe_traceZeroEquivTracelessMatTwo_apply {k : Type*} [Field k]
    (X : TraceZeroAdjoint.traceZeroSubmodule k) :
    ((traceZeroEquivTracelessMatTwo k X : CocyclesBigImage.TracelessMatTwo k) :
      Matrix (Fin 2) (Fin 2) k) = X.1 := rfl

@[scoped simp] theorem coe_traceZeroEquivTracelessMatTwo_symm_apply {k : Type*} [Field k]
    (Y : CocyclesBigImage.TracelessMatTwo k) :
    (((traceZeroEquivTracelessMatTwo k).symm Y : TraceZeroAdjoint.traceZeroSubmodule k) :
      Matrix (Fin 2) (Fin 2) k) = Y.1 := rfl

/-- Transported Cartan functional $\pi_{\mathrm{Cartan}} : \mathfrak{sl}_2(k) \to_k k$
(`\label{def:aps-adjoint-traceless-bridge}`). -/
def tracelessCartanProj (k : Type*) [Field k] : CocyclesBigImage.TracelessMatTwo k →ₗ[k] k :=
  (TraceZeroAdjoint.cartanProjection k).comp (traceZeroEquivTracelessMatTwo k).symm.toLinearMap

@[scoped simp] theorem tracelessCartanProj_apply {k : Type*} [Field k]
    (Y : CocyclesBigImage.TracelessMatTwo k) : tracelessCartanProj k Y = Y.1 0 0 := rfl

/-- Canonical $k$-linear cocycle evaluation inclusion $Z^1(G, M) \to_k (G \to M)$
(`\label{def:aps-adjoint-traceless-bridge}`). -/
def oneCocycleLinearEmbedding {G k M : Type*} [Group G] [CommRing k] [AddCommGroup M] [Module k M]
    (ρ : G →* (M ≃ₗ[k] M)) : CocyclesBigImage.OneCocycle ρ →ₗ[k] (G → M) :=
  (CocyclesBigImage.OneCocycle ρ).subtype

@[scoped simp] theorem oneCocycleLinearEmbedding_apply {G k M : Type*} [Group G] [CommRing k]
    [AddCommGroup M] [Module k M] (ρ : G →* (M ≃ₗ[k] M))
    (c : CocyclesBigImage.OneCocycle ρ) (g : G) :
    oneCocycleLinearEmbedding ρ c g = CocyclesBigImage.oneCocycleEval c g := rfl

private lemma matrix_fin2_ext_local {R : Type*} {A B : Matrix (Fin 2) (Fin 2) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

private lemma mul_fin2_local {R : Type*} [Semiring R] (A B : Matrix (Fin 2) (Fin 2) R)
    (i j : Fin 2) : (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private lemma traceless_ext {k : Type*} [Field k] {X Y : CocyclesBigImage.TracelessMatTwo k}
    (h00 : X.1 0 0 = Y.1 0 0) (h01 : X.1 0 1 = Y.1 0 1) (h10 : X.1 1 0 = Y.1 1 0) : X = Y :=
  (traceZeroEquivTracelessMatTwo k).symm.injective
    (TraceZeroAdjoint.traceZeroSubmodule_ext h00 h01 h10)

@[scoped simp] private lemma tr_sub {k : Type*} [Field k] (X Y : CocyclesBigImage.TracelessMatTwo k)
    (i j : Fin 2) : (X - Y).1 i j = X.1 i j - Y.1 i j := rfl
@[scoped simp] private lemma tr_smul {k : Type*} [Field k] (c : k)
    (X : CocyclesBigImage.TracelessMatTwo k) (i j : Fin 2) : (c • X).1 i j = c * X.1 i j := rfl
@[scoped simp] private lemma tr_neg {k : Type*} [Field k] (X : CocyclesBigImage.TracelessMatTwo k)
    (i j : Fin 2) : (-X).1 i j = -X.1 i j := rfl

/-- `traceZeroEquivTracelessMatTwo` maps `cartanH k` to `chevalleyH k`
(`\label{lem:aps-equivariance-and-cartan-separation}`). -/
theorem traceZeroEquivTracelessMatTwo_cartanH (k : Type*) [Field k] :
    traceZeroEquivTracelessMatTwo k (TraceZeroAdjoint.cartanH k) =
      CocyclesBigImage.chevalleyH k := by
  refine traceless_ext ?_ ?_ ?_
  · change (1 : k) = (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : k) -
      Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : k)) 0 0
    simp
  · change (0 : k) = (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : k) -
      Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : k)) 0 1
    simp
  · change (0 : k) = (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : k) -
      Matrix.single (1 : Fin 2) (1 : Fin 2) (1 : k)) 1 0
    simp

/-- `traceZeroEquivTracelessMatTwo` maps `rootE k` to `chevalleyE k`
(`\label{lem:aps-equivariance-and-cartan-separation}`). -/
theorem traceZeroEquivTracelessMatTwo_rootE (k : Type*) [Field k] :
    traceZeroEquivTracelessMatTwo k (TraceZeroAdjoint.rootE k) =
      CocyclesBigImage.chevalleyE k := Subtype.ext rfl

/-- `traceZeroEquivTracelessMatTwo` maps `rootF k` to `chevalleyF k`
(`\label{lem:aps-equivariance-and-cartan-separation}`). -/
theorem traceZeroEquivTracelessMatTwo_rootF (k : Type*) [Field k] :
    traceZeroEquivTracelessMatTwo k (TraceZeroAdjoint.rootF k) =
      CocyclesBigImage.chevalleyF k := Subtype.ext rfl

/-- Exact $\mathrm{GL}_2(k)$-equivariance between `tateTwistedAdjoint` and `adZeroTwistedRep`
(`\label{lem:aps-equivariance-and-cartan-separation}`). -/
theorem traceZeroEquivTracelessMatTwo_tateTwistedAdjoint {k : Type*} [Field k]
    (g : Matrix.GeneralLinearGroup (Fin 2) k) (X : TraceZeroAdjoint.traceZeroSubmodule k) :
    traceZeroEquivTracelessMatTwo k
        (TraceZeroAdjoint.tateTwistedAdjoint (Matrix.GeneralLinearGroup.det g) g X) =
      CocyclesBigImage.adZeroTwistedRep k g (traceZeroEquivTracelessMatTwo k X) := by
  apply Subtype.ext
  rw [coe_traceZeroEquivTracelessMatTwo_apply, CocyclesBigImage.adZeroTwistedRep_coe_apply,
    coe_traceZeroEquivTracelessMatTwo_apply]
  change ((Matrix.GeneralLinearGroup.det g : k) • TraceZeroAdjoint.adjointAction g X).1 =
    Matrix.det g.1 • (g.1 * X.1 * (g⁻¹).1)
  rw [SetLike.val_smul, TraceZeroAdjoint.coe_adjointAction_apply]
  rfl

/-- `tracelessCartanProj k` evaluates to $1$ on `chevalleyH k`
(`\label{lem:aps-equivariance-and-cartan-separation}`). -/
theorem tracelessCartanProj_chevalleyH (k : Type*) [Field k] :
    tracelessCartanProj k (CocyclesBigImage.chevalleyH k) = 1 := by
  rw [← traceZeroEquivTracelessMatTwo_cartanH, tracelessCartanProj_apply,
    coe_traceZeroEquivTracelessMatTwo_apply, TraceZeroAdjoint.cartanH_apply_zero_zero]

/-- Nonvanishing $\pi_{\mathrm{Cartan}} \neq 0$ over every field $k$
(`\label{lem:aps-equivariance-and-cartan-separation}`). -/
theorem tracelessCartanProj_ne_zero (k : Type*) [Field k] : tracelessCartanProj k ≠ 0 := fun h0 ↦
  one_ne_zero ((tracelessCartanProj_chevalleyH k).symm.trans
    (LinearMap.congr_fun h0 (CocyclesBigImage.chevalleyH k)))

/-- Every element of `CocyclesBigImage.OneCocycle ρ` satisfies `ChebotarevPrimeSieving.IsOneCocycle`
(`\label{lem:aps-equivariance-and-cartan-separation}`). -/
theorem isOneCocycle_oneCocycleLinearEmbedding {G k M : Type*} [Group G] [Field k]
    [AddCommGroup M] [Module k M] (ρ : G →* (M ≃ₗ[k] M)) (c : CocyclesBigImage.OneCocycle ρ) :
    ChebotarevPrimeSieving.IsOneCocycle ρ (oneCocycleLinearEmbedding ρ c) :=
  fun x y ↦ CocyclesBigImage.oneCocycleEval_mul c x y

/-! #### Irreducibility of $\mathrm{ad}^0(1)$ away from characteristic $2$ -/

private def mkGL2 {k : Type*} [Field k] (A B : Matrix (Fin 2) (Fin 2) k)
    (hAB : A * B = 1) (hBA : B * A = 1) : Matrix.GeneralLinearGroup (Fin 2) k := ⟨A, B, hAB, hBA⟩

private def mkInvGL2 {k : Type*} [Field k] (A : Matrix (Fin 2) (Fin 2) k) (hAA : A * A = 1) :
    Matrix.GeneralLinearGroup (Fin 2) k := ⟨A, A, hAA, hAA⟩

private def negFirstDiagGL2 (k : Type*) [Field k] : Matrix.GeneralLinearGroup (Fin 2) k :=
  mkInvGL2 (Matrix.of ![![-1, 0], ![0, 1]]) (matrix_fin2_ext_local (by simp [mul_fin2_local])
    (by simp [mul_fin2_local]) (by simp [mul_fin2_local]) (by simp [mul_fin2_local]))

private def swapGL2 (k : Type*) [Field k] : Matrix.GeneralLinearGroup (Fin 2) k :=
  mkInvGL2 (Matrix.of ![![0, 1], ![1, 0]]) (matrix_fin2_ext_local (by simp [mul_fin2_local])
    (by simp [mul_fin2_local]) (by simp [mul_fin2_local]) (by simp [mul_fin2_local]))

private def upperTransvectionGL2 (k : Type*) [Field k] : Matrix.GeneralLinearGroup (Fin 2) k :=
  mkGL2 (Matrix.of ![![1, 1], ![0, 1]]) (Matrix.of ![![1, -1], ![0, 1]])
    (matrix_fin2_ext_local (by simp [mul_fin2_local]) (by simp [mul_fin2_local])
      (by simp [mul_fin2_local]) (by simp [mul_fin2_local]))
    (matrix_fin2_ext_local (by simp [mul_fin2_local]) (by simp [mul_fin2_local])
      (by simp [mul_fin2_local]) (by simp [mul_fin2_local]))

private def lowerTransvectionGL2 (k : Type*) [Field k] : Matrix.GeneralLinearGroup (Fin 2) k :=
  mkGL2 (Matrix.of ![![1, 0], ![1, 1]]) (Matrix.of ![![1, 0], ![-1, 1]])
    (matrix_fin2_ext_local (by simp [mul_fin2_local]) (by simp [mul_fin2_local])
      (by simp [mul_fin2_local]) (by simp [mul_fin2_local]))
    (matrix_fin2_ext_local (by simp [mul_fin2_local]) (by simp [mul_fin2_local])
      (by simp [mul_fin2_local]) (by simp [mul_fin2_local]))

private lemma adZeroTwisted_entry {k : Type*} [Field k]
    (g : Matrix.GeneralLinearGroup (Fin 2) k) (X : CocyclesBigImage.TracelessMatTwo k)
    (i j : Fin 2) : (CocyclesBigImage.adZeroTwistedRep k g X).1 i j =
      Matrix.det g.val * ((g.val i 0 * X.1 0 0 + g.val i 1 * X.1 1 0) * g.inv 0 j +
        (g.val i 0 * X.1 0 1 + g.val i 1 * X.1 1 1) * g.inv 1 j) := by
  have hinv : (g⁻¹).1 = g.inv := rfl
  rw [CocyclesBigImage.adZeroTwistedRep_coe_apply, hinv, Matrix.smul_apply, smul_eq_mul,
    mul_fin2_local, mul_fin2_local, mul_fin2_local]

private lemma adZeroTwisted_negFirstDiag_sub {k : Type*} [Field k]
    (X : CocyclesBigImage.TracelessMatTwo k) :
    X - CocyclesBigImage.adZeroTwistedRep k (negFirstDiagGL2 k) X =
      (2 * X.1 0 0) • CocyclesBigImage.chevalleyH k := by
  have hdet : Matrix.det (negFirstDiagGL2 k).val = -1 := by
    rw [Matrix.det_fin_two]
    simp [negFirstDiagGL2, mkInvGL2]
  have hH := (traceZeroEquivTracelessMatTwo_cartanH k).symm
  refine traceless_ext ?_ ?_ ?_
  · rw [tr_sub, tr_smul, adZeroTwisted_entry, hdet, hH]
    simp [negFirstDiagGL2, mkInvGL2]
    ring
  · rw [tr_sub, tr_smul, adZeroTwisted_entry, hdet, hH]
    simp [negFirstDiagGL2, mkInvGL2]
  · rw [tr_sub, tr_smul, adZeroTwisted_entry, hdet, hH]
    simp [negFirstDiagGL2, mkInvGL2]

private lemma adZeroTwisted_upperTransvection_chevalleyH (k : Type*) [Field k] :
    CocyclesBigImage.chevalleyH k - CocyclesBigImage.adZeroTwistedRep k (upperTransvectionGL2 k)
        (CocyclesBigImage.chevalleyH k) = (2 : k) • CocyclesBigImage.chevalleyE k := by
  have hdet : Matrix.det (upperTransvectionGL2 k).val = 1 := by
    rw [Matrix.det_fin_two]
    simp [upperTransvectionGL2, mkGL2]
  have hH := (traceZeroEquivTracelessMatTwo_cartanH k).symm
  have hE := (traceZeroEquivTracelessMatTwo_rootE k).symm
  refine traceless_ext ?_ ?_ ?_
  · rw [tr_sub, tr_smul, adZeroTwisted_entry, hdet, hH, hE]
    simp [upperTransvectionGL2, mkGL2]
  · rw [tr_sub, tr_smul, adZeroTwisted_entry, hdet, hH, hE]
    simp [upperTransvectionGL2, mkGL2]
    ring
  · rw [tr_sub, tr_smul, adZeroTwisted_entry, hdet, hH, hE]
    simp [upperTransvectionGL2, mkGL2]

private lemma adZeroTwisted_swap_chevalleyE (k : Type*) [Field k] :
    -(CocyclesBigImage.adZeroTwistedRep k (swapGL2 k) (CocyclesBigImage.chevalleyE k)) =
      CocyclesBigImage.chevalleyF k := by
  have hdet : Matrix.det (swapGL2 k).val = -1 := by
    rw [Matrix.det_fin_two]
    simp [swapGL2, mkInvGL2]
  have hE := (traceZeroEquivTracelessMatTwo_rootE k).symm
  have hF := (traceZeroEquivTracelessMatTwo_rootF k).symm
  refine traceless_ext ?_ ?_ ?_
  · rw [tr_neg, adZeroTwisted_entry, hdet, hE, hF]
    simp [swapGL2, mkInvGL2]
  · rw [tr_neg, adZeroTwisted_entry, hdet, hE, hF]
    simp [swapGL2, mkInvGL2]
  · rw [tr_neg, adZeroTwisted_entry, hdet, hE, hF]
    simp [swapGL2, mkInvGL2]

private lemma adZeroTwisted_lowerTransvection_entry_zero_zero {k : Type*} [Field k]
    (X : CocyclesBigImage.TracelessMatTwo k) (h00 : X.1 0 0 = 0) :
    (CocyclesBigImage.adZeroTwistedRep k (lowerTransvectionGL2 k) X).1 0 0 = -X.1 0 1 := by
  have hdet : Matrix.det (lowerTransvectionGL2 k).val = 1 := by
    rw [Matrix.det_fin_two]
    simp [lowerTransvectionGL2, mkGL2]
  have htr : X.1 0 0 + X.1 1 1 = 0 := by
    simpa [Matrix.trace_fin_two] using CocyclesBigImage.mem_tracelessMatTwo_iff.mp X.2
  rw [h00, zero_add] at htr
  rw [adZeroTwisted_entry, hdet]
  simp [lowerTransvectionGL2, mkGL2, h00, htr]

private lemma adZeroTwisted_swap_entry_zero_one {k : Type*} [Field k]
    (X : CocyclesBigImage.TracelessMatTwo k) :
    (CocyclesBigImage.adZeroTwistedRep k (swapGL2 k) X).1 0 1 = -X.1 1 0 := by
  have hdet : Matrix.det (swapGL2 k).val = -1 := by
    rw [Matrix.det_fin_two]
    simp [swapGL2, mkInvGL2]
  rw [adZeroTwisted_entry, hdet]
  simp [swapGL2, mkInvGL2]

private lemma eq_top_of_chevalleyH_mem_invariant {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    {U : Submodule k (CocyclesBigImage.TracelessMatTwo k)}
    (hInv : ∀ g : Matrix.GeneralLinearGroup (Fin 2) k,
      U.map (CocyclesBigImage.adZeroTwistedRep k g).toLinearMap ≤ U)
    (hH : CocyclesBigImage.chevalleyH k ∈ U) : U = ⊤ := by
  have h2E : (2 : k) • CocyclesBigImage.chevalleyE k ∈ U := by
    rw [← adZeroTwisted_upperTransvection_chevalleyH k]
    exact U.sub_mem hH (hInv (upperTransvectionGL2 k) (Submodule.mem_map_of_mem hH))
  have hE : CocyclesBigImage.chevalleyE k ∈ U := by
    have hsm := U.smul_mem (2⁻¹ : k) h2E
    rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at hsm
  have hF : CocyclesBigImage.chevalleyF k ∈ U := by
    rw [← adZeroTwisted_swap_chevalleyE k]
    exact U.neg_mem (hInv (swapGL2 k) (Submodule.mem_map_of_mem hE))
  rw [eq_top_iff]
  intro Y _
  let X := (traceZeroEquivTracelessMatTwo k).symm Y
  have hlin := congrArg (traceZeroEquivTracelessMatTwo k)
    (TraceZeroAdjoint.eq_chevalley_linear_combination X)
  rw [LinearEquiv.apply_symm_apply, map_add, map_add, map_smul, map_smul, map_smul,
    traceZeroEquivTracelessMatTwo_cartanH, traceZeroEquivTracelessMatTwo_rootE,
    traceZeroEquivTracelessMatTwo_rootF] at hlin
  rw [hlin]
  exact U.add_mem (U.add_mem (U.smul_mem _ hH) (U.smul_mem _ hE)) (U.smul_mem _ hF)

private lemma chevalleyH_mem_of_entry_zero_zero_ne_zero {k : Type*} [Field k] (h2 : (2 : k) ≠ 0)
    {U : Submodule k (CocyclesBigImage.TracelessMatTwo k)}
    (hInv : ∀ g : Matrix.GeneralLinearGroup (Fin 2) k,
      U.map (CocyclesBigImage.adZeroTwistedRep k g).toLinearMap ≤ U)
    {Z : CocyclesBigImage.TracelessMatTwo k} (hZ : Z ∈ U) (h00 : Z.1 0 0 ≠ 0) :
    CocyclesBigImage.chevalleyH k ∈ U := by
  have h2Z : (2 * Z.1 0 0) • CocyclesBigImage.chevalleyH k ∈ U := by
    rw [← adZeroTwisted_negFirstDiag_sub Z]
    exact U.sub_mem hZ (hInv (negFirstDiagGL2 k) (Submodule.mem_map_of_mem hZ))
  have hsm := U.smul_mem (2 * Z.1 0 0)⁻¹ h2Z
  rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero h2 h00), one_smul] at hsm

/-- Over any field $k$ with $(2 : k) \neq 0$, $\mathrm{ad}^0(1)$ of $\mathrm{GL}_2(k)$ on
$\mathfrak{sl}_2(k)$ is irreducible (`\label{thm:aps-gl2-adzero-irreducible}`). -/
theorem isIrreducibleRep_adZeroTwisted (k : Type*) [Field k] (h2 : (2 : k) ≠ 0) :
    ChebotarevPrimeSieving.IsIrreducibleRep (CocyclesBigImage.adZeroTwistedRep k) := by
  refine ⟨⟨⟨0, CocyclesBigImage.chevalleyE k, (CocyclesBigImage.chevalleyE_ne_zero k).symm⟩⟩, ?_⟩
  intro U hInv
  by_cases hBot : U = ⊥
  · exact Or.inl hBot
  · right
    rcases Submodule.exists_mem_ne_zero_of_ne_bot hBot with ⟨X, hXU, hXne⟩
    apply eq_top_of_chevalleyH_mem_invariant h2 hInv
    by_cases h00 : X.1 0 0 ≠ 0
    · exact chevalleyH_mem_of_entry_zero_zero_ne_zero h2 hInv hXU h00
    · push Not at h00
      by_cases h01 : X.1 0 1 ≠ 0
      · let Z := CocyclesBigImage.adZeroTwistedRep k (lowerTransvectionGL2 k) X
        have hZ00 : Z.1 0 0 ≠ 0 := by
          rw [adZeroTwisted_lowerTransvection_entry_zero_zero X h00]
          exact neg_ne_zero.mpr h01
        exact chevalleyH_mem_of_entry_zero_zero_ne_zero h2 hInv
          (hInv (lowerTransvectionGL2 k) (Submodule.mem_map_of_mem hXU)) hZ00
      · push Not at h01
        have h10 : X.1 1 0 ≠ 0 := fun h10 ↦ hXne (traceless_ext h00 h01 h10)
        let Y := CocyclesBigImage.adZeroTwistedRep k (swapGL2 k) X
        have hYU : Y ∈ U := hInv (swapGL2 k) (Submodule.mem_map_of_mem hXU)
        by_cases hY00 : Y.1 0 0 ≠ 0
        · exact chevalleyH_mem_of_entry_zero_zero_ne_zero h2 hInv hYU hY00
        · push Not at hY00
          have hY01 : Y.1 0 1 ≠ 0 := by
            rw [adZeroTwisted_swap_entry_zero_one X]
            exact neg_ne_zero.mpr h10
          let Z := CocyclesBigImage.adZeroTwistedRep k (lowerTransvectionGL2 k) Y
          have hZ00 : Z.1 0 0 ≠ 0 := by
            rw [adZeroTwisted_lowerTransvection_entry_zero_zero Y hY00]
            exact neg_ne_zero.mpr hY01
          exact chevalleyH_mem_of_entry_zero_zero_ne_zero h2 hInv
            (hInv (lowerTransvectionGL2 k) (Submodule.mem_map_of_mem hYU)) hZ00

/-- Pulling back `adZeroTwistedRep k` along any surjective $\pi : G \to* \mathrm{GL}_2(k)$
preserves irreducibility when $(2 : k) \neq 0$ (`\label{thm:aps-gl2-adzero-irreducible}`). -/
theorem isIrreducibleRep_adZeroTwisted_comp {G k : Type*} [Group G] [Field k] (h2 : (2 : k) ≠ 0)
    (π : G →* Matrix.GeneralLinearGroup (Fin 2) k) (hπ : Function.Surjective π) :
    ChebotarevPrimeSieving.IsIrreducibleRep ((CocyclesBigImage.adZeroTwistedRep k).comp π) := by
  rcases isIrreducibleRep_adZeroTwisted k h2 with ⟨hNontriv, hSub⟩
  refine ⟨hNontriv, fun U hInv ↦ hSub U fun g ↦ ?_⟩
  rcases hπ g with ⟨x, rfl⟩
  exact hInv x

/-! #### Level-$N$ Product Big-Image Vanishing and Chebotarev Bridge for $p \ge 5$ -/

/-- Representation of $\mathrm{GL}_2(k) \times \Delta$ on $\mathfrak{sl}_2(k)$ via the first
projection (`\label{thm:aps-big-image-level-vanishing-and-chebotarev}`). -/
def adZeroTwistedProdRep (k Δ : Type*) [CommRing k] [Group Δ] :
    (Matrix.GeneralLinearGroup (Fin 2) k × Δ) →*
      (CocyclesBigImage.TracelessMatTwo k ≃ₗ[k] CocyclesBigImage.TracelessMatTwo k) :=
  (CocyclesBigImage.adZeroTwistedRep k).comp (MonoidHom.fst _ _)

@[scoped simp] theorem adZeroTwistedProdRep_apply {k Δ : Type*} [CommRing k] [Group Δ]
    (x : Matrix.GeneralLinearGroup (Fin 2) k × Δ) (X : CocyclesBigImage.TracelessMatTwo k) :
    adZeroTwistedProdRep k Δ x X = CocyclesBigImage.adZeroTwistedRep k x.1 X := rfl

/-- **Level-$N$ Big-Image Vanishing Theorem** (Taylor–Wiles 1995, Lemma 3, Wiles 1995, Lemma 1.12):
for every prime $p \ge 5$ and group $\Delta$, $(\mathrm{diag}(2, 2), 1)$ acts centrally by
$4 \neq 1$, forcing $H^1(\mathrm{GL}_2(\mathbb{F}_p) \times \Delta, \mathrm{ad}^0(1)) = 0$
(`\label{thm:aps-big-image-level-vanishing-and-chebotarev}`). -/
theorem h1_gl2_prod_adZeroTwisted_subsingleton (p : ℕ) [Fact (Nat.Prime p)] (hp5 : 5 ≤ p)
    (Δ : Type*) [Group Δ] :
    Subsingleton (CocyclesBigImage.FirstCohomology (adZeroTwistedProdRep (ZMod p) Δ)) := by
  let u₂ : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) (CocyclesBigImage.two_ne_zero_zmod_of_five_le hp5)
  let z : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) × Δ :=
    (CocyclesBigImage.scalarGL2 (ZMod p) u₂, 1)
  have hz : z ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (ZMod p) × Δ) := by
    rw [Subgroup.mem_center_iff]
    rintro ⟨g, δ⟩
    ext : 1
    · exact Subgroup.mem_center_iff.mp (CocyclesBigImage.scalarGL2_mem_center (ZMod p) u₂) g
    · simp [z]
  have hsq : ((u₂ : ZMod p) ^ 2) = (4 : ZMod p) := by
    change (2 : ZMod p) ^ 2 = 4
    norm_num
  apply CocyclesBigImage.h1_subsingleton_of_central_scalar (adZeroTwistedProdRep (ZMod p) Δ) hz
    (CocyclesBigImage.four_ne_one_zmod_of_five_le hp5)
  intro X
  rw [adZeroTwistedProdRep_apply, CocyclesBigImage.adZeroTwistedRep_scalarGL2, hsq]

/-- Level-$N$ Galois restriction injection onto $H_N = \ker \pi_N$ for primes $p \ge 5$
(`\label{thm:aps-big-image-level-vanishing-and-chebotarev}`). -/
theorem resToHom_injective_of_surjective_gl2_prod {G Δ : Type*} [Group G] [Group Δ]
    (p : ℕ) [Fact (Nat.Prime p)] (hp5 : 5 ≤ p)
    (π_N : G →* Matrix.GeneralLinearGroup (Fin 2) (ZMod p) × Δ) (hπ : Function.Surjective π_N) :
    Function.Injective (CocyclesBigImage.resToHom ((adZeroTwistedProdRep (ZMod p) Δ).comp π_N)
      π_N.ker (fun g hg ↦ by
        simp only [MonoidHom.mem_ker, MonoidHom.comp_apply] at hg ⊢
        rw [hg, map_one])) := by
  have htriv : π_N.ker ≤ ((adZeroTwistedProdRep (ZMod p) Δ).comp π_N).ker := fun g hg ↦ by
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply] at hg ⊢
    rw [hg, map_one]
  apply CocyclesBigImage.resToHom_injective_of_h1_quotient_subsingleton _ _ htriv
  let e := QuotientGroup.quotientKerEquivOfSurjective π_N hπ
  have hrep : CocyclesBigImage.quotientRep ((adZeroTwistedProdRep (ZMod p) Δ).comp π_N)
      π_N.ker htriv = (adZeroTwistedProdRep (ZMod p) Δ).comp e.toMonoidHom :=
    MonoidHom.ext fun q ↦ LinearEquiv.ext fun X ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      rfl
  rw [hrep]
  have _ := h1_gl2_prod_adZeroTwisted_subsingleton p hp5 Δ
  exact (CocyclesBigImage.firstCohomologyCongrMulEquiv e
    (adZeroTwistedProdRep (ZMod p) Δ)).toEquiv.subsingleton

/-- **Unified Residual Big-Image to Chebotarev Candidate Bridge** for primes $p \ge 5$
(`\label{thm:aps-big-image-level-vanishing-and-chebotarev}`). -/
def bigImageChebotarevCandidateSpace {PrimeIdx DualSelmer G Δ : Type*}
    (p : ℕ) [Fact (Nat.Prime p)] (hp5 : 5 ≤ p)
    [AddCommGroup DualSelmer] [Module (ZMod p) DualSelmer] [Group G] [Group Δ]
    (π_N : G →* Matrix.GeneralLinearGroup (Fin 2) (ZMod p) × Δ)
    (hπ : Function.Surjective π_N) (σ₀ : G)
    (cocycleLift : DualSelmer →ₗ[ZMod p]
      CocyclesBigImage.OneCocycle ((adZeroTwistedProdRep (ZMod p) Δ).comp π_N))
    (hClassInj : Function.Injective
      ((CocyclesBigImage.firstCohomologyMk
        ((adZeroTwistedProdRep (ZMod p) Δ).comp π_N)).comp cocycleLift))
    (ramified : Finset PrimeIdx) (frob : PrimeIdx → G)
    (hCheb : ∀ (g : G) (B : Finset PrimeIdx), ∃ q : PrimeIdx, q ∉ B ∧ frob q = g) :
    ChebotarevPrimeSieving.ChebotarevCandidateSpace (ZMod p) PrimeIdx DualSelmer :=
  let ρ := (adZeroTwistedProdRep (ZMod p) Δ).comp π_N
  have hIrr : ChebotarevPrimeSieving.IsIrreducibleRep ρ :=
    isIrreducibleRep_adZeroTwisted_comp (CocyclesBigImage.two_ne_zero_zmod_of_five_le hp5)
      ((MonoidHom.fst _ _).comp π_N) (Prod.fst_surjective.comp hπ)
  have hTriv : ChebotarevPrimeSieving.ActsTriviallyOnSubgroup ρ π_N.ker := fun g hg ↦ by
    change (adZeroTwistedProdRep (ZMod p) Δ) (π_N g) = 1
    rw [MonoidHom.mem_ker.mp hg, map_one]
  ChebotarevPrimeSieving.chebotarevCandidateSpaceOfIrreducibleCocycle
    ρ π_N.ker hTriv hIrr π_N (le_refl _) σ₀
    (tracelessCartanProj (ZMod p)) (tracelessCartanProj_ne_zero (ZMod p))
    ((oneCocycleLinearEmbedding ρ).comp cocycleLift)
    (fun ψ ↦ isOneCocycle_oneCocycleLinearEmbedding ρ (cocycleLift ψ))
    (fun ψ hψ ↦ by
      by_contra hall
      push Not at hall
      have htriv_ker : π_N.ker ≤ ρ.ker := fun g hg ↦ by
        simp only [ρ, MonoidHom.mem_ker, MonoidHom.comp_apply] at hg ⊢
        rw [hg, map_one]
      have hResZero : CocyclesBigImage.resToHom ρ π_N.ker htriv_ker
          (CocyclesBigImage.firstCohomologyMk ρ (cocycleLift ψ)) = 0 := by
        rw [CocyclesBigImage.resToHom_mk]
        exact CocyclesBigImage.equivariantHom_ext fun n ↦ hall n.1 n.2
      exact hψ (hClassInj ((resToHom_injective_of_surjective_gl2_prod p hp5 π_N hπ
        (hResZero.trans (map_zero _).symm)).trans (map_zero _).symm)))
    ramified frob hCheb

end AdjointCohomologyBridge

/-! ### Part 2: Cyclotomic Infinitude of Taylor–Wiles Primes and `TaylorWilesSelmerSpace` -/

section CyclotomicInfinitudeAndSelmerSpace

private lemma geom_sum_mul_sub_one {R : Type*} [CommRing R] (x : R) :
    ∀ n : ℕ, (∑ i ∈ Finset.range n, x ^ i) * (x - 1) = x ^ n - 1
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, add_mul, geom_sum_mul_sub_one x n, pow_succ]
      ring

private lemma geom_sum_nat_eq_mul_add_one (y : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    (∑ i ∈ Finset.range p, y ^ i) = y * (∑ i ∈ Finset.range (p - 1), y ^ i) + 1 := by
  have hp_eq : p = (p - 1) + 1 := (Nat.sub_add_cancel hp).symm
  conv_lhs => rw [hp_eq, Finset.sum_range_succ']
  have hmul : (∑ k ∈ Finset.range (p - 1), y ^ (k + 1)) =
      y * ∑ k ∈ Finset.range (p - 1), y ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ, mul_comm]
  rw [hmul, pow_zero]

/-- **Unconditional Cyclotomic Existence of Arbitrarily Large Level-$N$ Taylor–Wiles Primes**:
for every prime $p$, level $N \ge 1$, and $M \in \mathbb{N}$, there exists a prime $q > M$
($q \neq p$) satisfying `IsTaylorWilesPrimeMod p N q` (`\label{thm:aps-infinitude-tw-primes}`). -/
theorem exists_gt_isTaylorWilesPrimeMod {p N : ℕ} (hp : Nat.Prime p) (hN : 1 ≤ N) (M : ℕ) :
    ∃ q : ℕ, M < q ∧ TraceZeroAdjoint.IsTaylorWilesPrimeMod p N q := by
  let B : ℕ := p * Nat.factorial (M + 1)
  have hB_ge_two : 2 ≤ B :=
    le_trans (by decide : 2 ≤ 2 * 1) (Nat.mul_le_mul hp.two_le (Nat.factorial_pos (M + 1)))
  let e : ℕ := p ^ (N - 1)
  have he_pos : 1 ≤ e := Nat.one_le_pow (N - 1) p hp.pos
  have he_mul : e * p = p ^ N := by
    change p ^ (N - 1) * p = p ^ N
    rw [← pow_succ, Nat.sub_add_cancel hN]
  let y : ℕ := B ^ e
  have hy_ge_two : 2 ≤ y := le_trans hB_ge_two (Nat.le_self_pow (by omega : e ≠ 0) B)
  let S : ℕ := ∑ i ∈ Finset.range p, y ^ i
  have hS_decomp : S = y * (∑ i ∈ Finset.range (p - 1), y ^ i) + 1 :=
    geom_sum_nat_eq_mul_add_one y (le_trans (by decide : 1 ≤ 2) hp.two_le)
  have hS_ge_three : 3 ≤ S := by
    have hp2 := hp.two_le
    have hsum_pos : 1 ≤ ∑ i ∈ Finset.range (p - 1), y ^ i := by
      rw [geom_sum_nat_eq_mul_add_one y (by omega)]
      omega
    have hprod : 2 ≤ y * ∑ i ∈ Finset.range (p - 1), y ^ i :=
      le_trans (by decide : 2 ≤ 2 * 1) (Nat.mul_le_mul hy_ge_two hsum_pos)
    omega
  let q : ℕ := S.minFac
  have hq_prime : Nat.Prime q := Nat.minFac_prime (by omega : S ≠ 1)
  have hq_dvd_S : q ∣ S := Nat.minFac_dvd S
  have hq_not_dvd_B : ¬ (q ∣ B) := fun hqB ↦ by
    have hq_mul : q ∣ y * (∑ i ∈ Finset.range (p - 1), y ^ i) :=
      dvd_mul_of_dvd_left (dvd_pow hqB (by omega : e ≠ 0)) _
    rw [hS_decomp] at hq_dvd_S
    exact hq_prime.not_dvd_one ((Nat.dvd_add_right hq_mul).mp hq_dvd_S)
  have hq_ne_p : q ≠ p := fun hqp ↦ hq_not_dvd_B (hqp ▸ dvd_mul_right p _)
  have hMq : M < q := by
    by_contra hle
    push Not at hle
    exact hq_not_dvd_B (dvd_mul_of_dvd_right (Nat.dvd_factorial hq_prime.pos (by omega)) p)
  have hS_zmod : (S : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff S q).mpr hq_dvd_S
  have hS_cast : (S : ZMod q) = ∑ i ∈ Finset.range p, (y : ZMod q) ^ i := by
    dsimp [S]
    push_cast
    rfl
  have hyp_one : (y : ZMod q) ^ p = 1 := by
    have hgeom := geom_sum_mul_sub_one (y : ZMod q) p
    rw [← hS_cast, hS_zmod, zero_mul] at hgeom
    exact sub_eq_zero.mp hgeom.symm
  have hBpN_one : (B : ZMod q) ^ (p ^ N) = 1 := by
    rw [← he_mul, pow_mul]
    simpa [y] using hyp_one
  have hB_mul_inv : (B : ZMod q) * ((B : ZMod q) ^ (p ^ N - 1)) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow N p hp.pos)]
    exact hBpN_one
  have hB_inv_mul : ((B : ZMod q) ^ (p ^ N - 1)) * (B : ZMod q) = 1 := by
    rw [mul_comm]
    exact hB_mul_inv
  let u : (ZMod q)ˣ := ⟨(B : ZMod q), (B : ZMod q) ^ (p ^ N - 1), hB_mul_inv, hB_inv_mul⟩
  have hu_pow : u ^ (p ^ N) = 1 := Units.ext (by
    rw [Units.val_pow_eq_pow_val]
    exact hBpN_one)
  have hord_dvd : orderOf u ∣ p ^ N := orderOf_dvd_iff_pow_eq_one.mpr hu_pow
  have hord_not_dvd : ¬ (orderOf u ∣ p ^ (N - 1)) := fun hdvd ↦ by
    have hval := congrArg Units.val (orderOf_dvd_iff_pow_eq_one.mp hdvd : u ^ e = 1)
    rw [Units.val_pow_eq_pow_val] at hval
    have hy1 : (y : ZMod q) = 1 := by simpa [u, y] using hval
    have hp_zero : (p : ZMod q) = 0 := by
      rw [← hS_zmod, hS_cast]
      simp [hy1]
    exact hq_ne_p ((Nat.prime_dvd_prime_iff_eq hq_prime hp).mp
      ((ZMod.natCast_eq_zero_iff p q).mp hp_zero))
  have hord_eq : orderOf u = p ^ N := by
    have hsucc : (N - 1) + 1 = N := Nat.sub_add_cancel hN
    rw [← hsucc] at hord_dvd ⊢
    exact Nat.eq_prime_pow_of_dvd_least_prime_pow hp hord_not_dvd hord_dvd
  have hdvd_card : p ^ N ∣ Nat.card (ZMod q)ˣ := hord_eq ▸ orderOf_dvd_natCard (x := u)
  rw [@TraceZeroAdjoint.natCard_zmod_units_fact q ⟨hq_prime⟩] at hdvd_card
  exact ⟨q, hMq, ⟨hp, hN, hq_prime, hq_ne_p, hdvd_card⟩⟩

/-- Existence of arbitrarily large primes $q > M$ ($q \neq p$) admitting a surjective tame inertia
homomorphism onto $\mathrm{Multiplicative}(\mathbb{Z}/p^N\mathbb{Z})$ of order $p^N$
(`\label{thm:aps-infinitude-tw-primes}`). -/
theorem exists_tw_prime_inertia_surjection_gt {p N : ℕ} (hp : Nat.Prime p) (hN : 1 ≤ N) (M : ℕ) :
    ∃ (q : ℕ) (htw : TraceZeroAdjoint.IsTaylorWilesPrimeMod p N q),
      M < q ∧ Function.Surjective (TraceZeroAdjoint.inertiaQuotientHom htw) ∧
      Nat.card (Multiplicative (ZMod (p ^ N))) = p ^ N ∧
      ∃ u : (ZMod q)ˣ, orderOf (TraceZeroAdjoint.inertiaQuotientHom htw u) = p ^ N := by
  rcases exists_gt_isTaylorWilesPrimeMod hp hN M with ⟨q, hMq, htw⟩
  exact ⟨q, htw, hMq, TraceZeroAdjoint.inertiaQuotientHom_surjective htw,
    TraceZeroAdjoint.natCard_multiplicative_zmod_pow p N,
    TraceZeroAdjoint.exists_unit_map_orderOf_eq_pow htw⟩

/-! #### `TaylorWilesSelmerSpace` and Strictified Dual-Selmer Equivalence -/

/-- Level-$N$ Taylor–Wiles global-local Selmer space over $k$, coupling a
`PoitouTateLocalizationComplex` with Cartan-line conditions, regular diagonal Frobenius data, and
Chebotarev Frobenius evaluation functionals (`\label{def:aps-taylor-wiles-selmer-space}`). -/
structure TaylorWilesSelmerSpace (k : Type*) [Field k] (p N : ℕ)
    (Places : Type*) [Fintype Places] [DecidableEq Places] (H1Glob H1DualGlob : Type*)
    [AddCommGroup H1Glob] [Module k H1Glob] [FiniteDimensional k H1Glob]
    [AddCommGroup H1DualGlob] [Module k H1DualGlob] [FiniteDimensional k H1DualGlob]
    (H1Loc H1DualLoc : Places → Type*)
    [∀ v, AddCommGroup (H1Loc v)] [∀ v, Module k (H1Loc v)] [∀ v, FiniteDimensional k (H1Loc v)]
    [∀ v, AddCommGroup (H1DualLoc v)] [∀ v, Module k (H1DualLoc v)]
    [∀ v, FiniteDimensional k (H1DualLoc v)] where
  /-- Underlying Poitou–Tate localization complex. -/
  complex : GreenbergWilesDuality.PoitouTateLocalizationComplex k Places
    H1Glob H1DualGlob H1Loc H1DualLoc
  /-- Base local Selmer condition family $L = (L_v)_{v \in \mathrm{Places}}$. -/
  baseCond : ∀ v : Places, Submodule k (H1Loc v)
  /-- Locus of admissible level-$N$ Taylor–Wiles candidate places. -/
  admissible : Set Places
  /-- Arithmetic residue-field norm $\mathrm{N}(q) \in \mathbb{N}$ at each place. -/
  normNat : Places → ℕ
  /-- Regular diagonal Frobenius eigenvalues attached to each place. -/
  frobAt : Places → TraceZeroAdjoint.RegularDiagonalFrobenius k
  /-- Local Frobenius Cartan evaluation functional on the base dual Selmer group. -/
  evalAt : Places → (GreenbergWilesDuality.dualSelmerSubspace complex baseCond →ₗ[k] k)
  /-- Every admissible place is a level-$N$ Taylor–Wiles prime. -/
  twPrime_of_admissible : ∀ ⦃q : Places⦄, q ∈ admissible →
    TraceZeroAdjoint.IsTaylorWilesPrimeMod p N (normNat q)
  /-- Every admissible place carries a Cartan-line local condition. -/
  cartan_of_admissible : ∀ ⦃q : Places⦄, q ∈ admissible →
    GreenbergWilesDuality.IsCartanLocalCond (baseCond q)
  /-- Local dual localization vanishes at $q \in \mathrm{admissible}$ iff `evalAt q` vanishes. -/
  locDual_eq_zero_iff_evalAt : ∀ ⦃q : Places⦄, q ∈ admissible →
    ∀ ψ : GreenbergWilesDuality.dualSelmerSubspace complex baseCond,
      complex.locDual ψ.1 q = 0 ↔ evalAt q ψ = 0
  /-- Every nonzero dual Selmer class is detected at an admissible place. -/
  exists_admissible_eval_ne_zero :
    ∀ ⦃ψ : GreenbergWilesDuality.dualSelmerSubspace complex baseCond⦄,
      ψ ≠ 0 → ∃ q ∈ admissible, evalAt q ψ ≠ 0

section SelmerSpaceAPI

variable {k : Type*} [Field k] {p N : ℕ} {Places : Type*} [Fintype Places] [DecidableEq Places]
  {H1Glob H1DualGlob : Type*}
  [AddCommGroup H1Glob] [Module k H1Glob] [FiniteDimensional k H1Glob]
  [AddCommGroup H1DualGlob] [Module k H1DualGlob] [FiniteDimensional k H1DualGlob]
  {H1Loc H1DualLoc : Places → Type*}
  [∀ v, AddCommGroup (H1Loc v)] [∀ v, Module k (H1Loc v)] [∀ v, FiniteDimensional k (H1Loc v)]
  [∀ v, AddCommGroup (H1DualLoc v)] [∀ v, Module k (H1DualLoc v)]
  [∀ v, FiniteDimensional k (H1DualLoc v)]
  (T : TaylorWilesSelmerSpace k p N Places H1Glob H1DualGlob H1Loc H1DualLoc)

/-- Base primal Selmer subspace $H^1_L$ (`\label{def:aps-taylor-wiles-selmer-space}`). -/
def TaylorWilesSelmerSpace.primalSelmer : Submodule k H1Glob :=
  GreenbergWilesDuality.selmerSubspace T.complex T.baseCond

/-- Base dual Selmer subspace $H^{1*}_{L^\perp}$ (`\label{def:aps-taylor-wiles-selmer-space}`). -/
def TaylorWilesSelmerSpace.dualSelmer : Submodule k H1DualGlob :=
  GreenbergWilesDuality.dualSelmerSubspace T.complex T.baseCond

/-- Primal Selmer subspace $H^1_{L_Q}$ relaxed at $Q$
(`\label{def:aps-taylor-wiles-selmer-space}`). -/
def TaylorWilesSelmerSpace.relaxedSelmer (Q : Finset Places) : Submodule k H1Glob :=
  GreenbergWilesDuality.selmerSubspace T.complex (GreenbergWilesDuality.relaxAtFinset T.baseCond Q)

/-- Dual Selmer subspace $H^{1*}_{L_Q^\perp}$ strictified at $Q$
(`\label{def:aps-taylor-wiles-selmer-space}`). -/
def TaylorWilesSelmerSpace.relaxedDualSelmer (Q : Finset Places) : Submodule k H1DualGlob :=
  GreenbergWilesDuality.dualSelmerSubspace T.complex
    (GreenbergWilesDuality.relaxAtFinset T.baseCond Q)

@[scoped simp] theorem mem_primalSelmer_iff (x : H1Glob) :
    x ∈ T.primalSelmer ↔ ∀ v : Places, T.complex.loc x v ∈ T.baseCond v :=
  GreenbergWilesDuality.mem_selmerSubspace T.complex T.baseCond x

@[scoped simp] theorem mem_dualSelmer_iff (ψ : H1DualGlob) :
    ψ ∈ T.dualSelmer ↔
      ∀ v : Places, T.complex.locDual ψ v ∈ (T.complex.P v).orthogonalCond (T.baseCond v) :=
  GreenbergWilesDuality.mem_dualSelmerSubspace T.complex T.baseCond ψ

@[scoped simp] theorem relaxedSelmer_empty : T.relaxedSelmer ∅ = T.primalSelmer := by
  simp [TaylorWilesSelmerSpace.relaxedSelmer, TaylorWilesSelmerSpace.primalSelmer]

@[scoped simp] theorem relaxedDualSelmer_empty : T.relaxedDualSelmer ∅ = T.dualSelmer := by
  simp [TaylorWilesSelmerSpace.relaxedDualSelmer, TaylorWilesSelmerSpace.dualSelmer]

/-- Canonical $k$-linear isomorphism identifying `T.relaxedDualSelmer Q` with
`ChebotarevPrimeSieving.strictDualSelmer T.evalAt Q` for $Q \subseteq T.\mathrm{admissible}$
(`\label{lem:aps-relaxed-dual-strict-equiv}`). -/
def relaxedDualSelmerEquivStrict (Q : Finset Places) (hQ : ∀ q ∈ Q, q ∈ T.admissible) :
    T.relaxedDualSelmer Q ≃ₗ[k] ChebotarevPrimeSieving.strictDualSelmer T.evalAt Q where
  toFun u :=
    have hu := (GreenbergWilesDuality.mem_dualSelmerSubspace_relaxAtFinset_iff
      T.complex T.baseCond Q u.1).mp u.2
    ⟨⟨u.1, hu.1⟩, (ChebotarevPrimeSieving.mem_strictDualSelmer_iff T.evalAt Q ⟨u.1, hu.1⟩).mpr
      fun q hq ↦ (T.locDual_eq_zero_iff_evalAt (hQ q hq) ⟨u.1, hu.1⟩).mp (hu.2 q hq)⟩
  invFun w :=
    ⟨w.1.1, (GreenbergWilesDuality.mem_dualSelmerSubspace_relaxAtFinset_iff
      T.complex T.baseCond Q w.1.1).mpr ⟨w.1.2, fun q hq ↦
        (T.locDual_eq_zero_iff_evalAt (hQ q hq) w.1).mpr
          ((ChebotarevPrimeSieving.mem_strictDualSelmer_iff T.evalAt Q w.1).mp w.2 q hq)⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Dimension equality between `T.relaxedDualSelmer Q` and `strictDualSelmer T.evalAt Q`
(`\label{lem:aps-relaxed-dual-strict-equiv}`). -/
theorem finrank_relaxedDualSelmer_eq_strict (Q : Finset Places) (hQ : ∀ q ∈ Q, q ∈ T.admissible) :
    Module.finrank k (T.relaxedDualSelmer Q) =
      Module.finrank k (ChebotarevPrimeSieving.strictDualSelmer T.evalAt Q) :=
  (relaxedDualSelmerEquivStrict T Q hQ).finrank_eq

/-- Equivalence `T.relaxedDualSelmer Q = ⊥ ↔ strictDualSelmer T.evalAt Q = ⊥`
(`\label{lem:aps-relaxed-dual-strict-equiv}`). -/
theorem relaxedDualSelmer_eq_bot_iff_strict_eq_bot (Q : Finset Places)
    (hQ : ∀ q ∈ Q, q ∈ T.admissible) :
    T.relaxedDualSelmer Q = ⊥ ↔ ChebotarevPrimeSieving.strictDualSelmer T.evalAt Q = ⊥ := by
  rw [← Submodule.finrank_eq_zero, ← Submodule.finrank_eq_zero,
    finrank_relaxedDualSelmer_eq_strict T Q hQ]

private theorem exists_partial_admissible_killing :
    ∀ {t : ℕ}, t ≤ Module.finrank k T.dualSelmer →
      ∃ Q : Finset Places, (∀ q ∈ Q, q ∈ T.admissible) ∧ Q.card = t ∧
        Module.finrank k (ChebotarevPrimeSieving.strictDualSelmer T.evalAt Q) + t =
          Module.finrank k T.dualSelmer
  | 0, _ => by
      refine ⟨∅, fun q hq ↦ False.elim (Finset.notMem_empty q hq), Finset.card_empty, ?_⟩
      rw [ChebotarevPrimeSieving.strictDualSelmer_empty, finrank_top, add_zero]
      rfl
  | t + 1, ht => by
      rcases exists_partial_admissible_killing (Nat.le_of_succ_le ht) with
        ⟨Q, hQadm, hQcard, hQdim⟩
      have hpos : 0 < Module.finrank k (ChebotarevPrimeSieving.strictDualSelmer T.evalAt Q) := by
        omega
      rcases Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp hpos) with
        ⟨ψ₀, hψ₀_mem, hψ₀_ne⟩
      rcases T.exists_admissible_eval_ne_zero hψ₀_ne with ⟨q, hq_adm, hq_ne⟩
      have hq_notMem : q ∉ Q := fun hqQ ↦
        hq_ne ((ChebotarevPrimeSieving.mem_strictDualSelmer_iff T.evalAt Q ψ₀).mp hψ₀_mem q hqQ)
      have hstep := ChebotarevPrimeSieving.finrank_strictDualSelmer_insert_add_one
        T.evalAt Q hψ₀_mem hq_ne
      refine ⟨insert q Q, ?_, Finset.card_insert_of_notMem hq_notMem ▸ congrArg Nat.succ hQcard,
        by omega⟩
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hrQ
      · exact hq_adm
      · exact hQadm r hrQ

/-- Self-avoiding greedy Chebotarev basis-killing on `TaylorWilesSelmerSpace`
(`\label{lem:aps-relaxed-dual-strict-equiv}`). -/
theorem exists_admissible_finset_jointEval_bijective :
    ∃ Q : Finset Places, (∀ q ∈ Q, q ∈ T.admissible) ∧ Q.card = Module.finrank k T.dualSelmer ∧
      Function.Bijective (ChebotarevPrimeSieving.jointEval T.evalAt Q) ∧
      T.relaxedDualSelmer Q = ⊥ := by
  rcases exists_partial_admissible_killing T (le_refl _) with ⟨Q, hQadm, hQcard, hQdim⟩
  have hstrict_bot : ChebotarevPrimeSieving.strictDualSelmer T.evalAt Q = ⊥ :=
    Submodule.finrank_eq_zero.mp (by omega)
  have hinj : Function.Injective (ChebotarevPrimeSieving.jointEval T.evalAt Q) :=
    LinearMap.ker_eq_bot.mp hstrict_bot
  have hdim_cod : Module.finrank k T.dualSelmer = Module.finrank k (Q → k) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    exact hQcard.symm
  exact ⟨Q, hQadm, hQcard,
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_cod).mp hinj⟩,
    (relaxedDualSelmer_eq_bot_iff_strict_eq_bot T Q hQadm).mpr hstrict_bot⟩

/-! ### Part 3: End-to-End Auxiliary Prime Existence, $g = r$ Coincidence, Irredundancy & Towers -/

/-- **End-to-End Level-$N$ Taylor–Wiles Auxiliary Prime Existence & Dual-Selmer Vanishing Theorem**
(Taylor–Wiles 1995, §1, Wiles 1995, Proposition 1.6, Diamond 1997, §3)
(`\label{thm:aps-auxiliary-prime-existence}`). -/
theorem exists_taylor_wiles_auxiliary_prime_set :
    ∃ Q : Finset Places,
      (∀ q ∈ Q, q ∈ T.admissible ∧ p ^ N ∣ (T.normNat q - 1)) ∧
      Q.card = Module.finrank k T.dualSelmer ∧
      (∀ q ∈ Q,
        (∃ htw : TraceZeroAdjoint.IsTaylorWilesPrimeMod p N (T.normNat q),
          Function.Surjective (TraceZeroAdjoint.inertiaQuotientHom htw)) ∧
        Module.finrank k (TraceZeroAdjoint.frobeniusFixedSubspace (T.frobAt q).unit) = 1) ∧
      Function.Bijective (ChebotarevPrimeSieving.jointEval T.evalAt Q) ∧
      T.relaxedDualSelmer Q = ⊥ ∧
      Module.finrank k (T.relaxedSelmer Q) = Module.finrank k T.primalSelmer := by
  rcases exists_admissible_finset_jointEval_bijective T with ⟨Q, hQadm, hQcard, hbij, hKill⟩
  have hec := GreenbergWilesDuality.eulerChar_relaxAtFinset_sub_eq_card T.complex T.baseCond Q
    (fun q hq ↦ (T.cartan_of_admissible (hQadm q hq)).1)
    (fun q hq ↦ (T.cartan_of_admissible (hQadm q hq)).2)
  change ((Module.finrank k (T.relaxedSelmer Q) : ℤ) -
      (Module.finrank k (T.relaxedDualSelmer Q) : ℤ)) -
    ((Module.finrank k T.primalSelmer : ℤ) - (Module.finrank k T.dualSelmer : ℤ)) =
      (Q.card : ℤ) at hec
  rw [hKill, finrank_bot, hQcard] at hec
  refine ⟨Q, fun q hq ↦ ⟨hQadm q hq, (T.twPrime_of_admissible (hQadm q hq)).pow_dvd_pred⟩,
    hQcard, fun q hq ↦ ⟨⟨T.twPrime_of_admissible (hQadm q hq),
      TraceZeroAdjoint.inertiaQuotientHom_surjective (T.twPrime_of_admissible (hQadm q hq))⟩,
      TraceZeroAdjoint.finrank_frobeniusFixedSubspace_eq_one (T.frobAt q)⟩,
    hbij, hKill, by omega⟩

/-- **Single-Prime Irredundancy**: dropping any $q_0 \in Q$ restores `finrank = 1` on the dual
Selmer group while preserving `finrank T.primalSelmer`
(`\label{cor:aps-balanced-coincidence-and-irredundancy}`). -/
theorem relaxedDualSelmer_erase_finrank_eq_one (Q : Finset Places)
    (hQadm : ∀ q ∈ Q, q ∈ T.admissible)
    (hbij : Function.Bijective (ChebotarevPrimeSieving.jointEval T.evalAt Q))
    {q₀ : Places} (hq₀ : q₀ ∈ Q) :
    Module.finrank k (T.relaxedDualSelmer (Q.erase q₀)) = 1 ∧
      T.relaxedDualSelmer (Q.erase q₀) ≠ ⊥ ∧
      Module.finrank k (T.relaxedSelmer (Q.erase q₀)) = Module.finrank k T.primalSelmer := by
  have hErAdm : ∀ q ∈ Q.erase q₀, q ∈ T.admissible :=
    fun q hq ↦ hQadm q (Finset.mem_of_mem_erase hq)
  have hDualOne : Module.finrank k (T.relaxedDualSelmer (Q.erase q₀)) = 1 :=
    (finrank_relaxedDualSelmer_eq_strict T (Q.erase q₀) hErAdm).trans
      (ChebotarevPrimeSieving.finrank_strictDualSelmer_erase_eq_one T.evalAt Q hbij hq₀).1
  have hQcard : Q.card = Module.finrank k T.dualSelmer := by
    have hEq := (LinearEquiv.ofBijective (ChebotarevPrimeSieving.jointEval T.evalAt Q)
      hbij).finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hEq
    exact hEq.symm
  have hErCard : (Q.erase q₀).card + 1 = Module.finrank k T.dualSelmer :=
    (Finset.card_erase_add_one hq₀).trans hQcard
  have hec := GreenbergWilesDuality.eulerChar_relaxAtFinset_sub_eq_card
    T.complex T.baseCond (Q.erase q₀)
    (fun q hq ↦ (T.cartan_of_admissible (hErAdm q hq)).1)
    (fun q hq ↦ (T.cartan_of_admissible (hErAdm q hq)).2)
  change ((Module.finrank k (T.relaxedSelmer (Q.erase q₀)) : ℤ) -
      (Module.finrank k (T.relaxedDualSelmer (Q.erase q₀)) : ℤ)) -
    ((Module.finrank k T.primalSelmer : ℤ) - (Module.finrank k T.dualSelmer : ℤ)) =
      ((Q.erase q₀).card : ℤ) at hec
  rw [hDualOne] at hec
  exact ⟨hDualOne, Submodule.one_le_finrank_iff.mp (by omega), by omega⟩

/-- **Strict Minimality Lower Bound (`|S| < r`)**: for any Cartan-line subset $S$ with $|S| < r$,
`T.relaxedDualSelmer S` has dimension $\ge r - |S| \ge 1$
(`\label{cor:aps-balanced-coincidence-and-irredundancy}`). -/
theorem cannot_kill_relaxedDualSelmer_of_card_lt (S : Finset Places)
    (hCartan : ∀ q ∈ S, GreenbergWilesDuality.IsCartanLocalCond (T.baseCond q))
    (hLt : S.card < Module.finrank k T.dualSelmer) :
    Module.finrank k T.dualSelmer - S.card ≤ Module.finrank k (T.relaxedDualSelmer S) ∧
      T.relaxedDualSelmer S ≠ ⊥ := by
  have hSelLe : Module.finrank k T.primalSelmer ≤ Module.finrank k (T.relaxedSelmer S) :=
    Submodule.finrank_mono (GreenbergWilesDuality.selmerSubspace_mono T.complex fun v ↦ by
      by_cases hv : v ∈ S
      · rw [GreenbergWilesDuality.relaxAtFinset_of_mem T.baseCond hv]
        exact le_top
      · rw [GreenbergWilesDuality.relaxAtFinset_of_notMem T.baseCond hv])
  have hec := GreenbergWilesDuality.eulerChar_relaxAtFinset_sub_eq_card T.complex T.baseCond S
    (fun q hq ↦ (hCartan q hq).1) (fun q hq ↦ (hCartan q hq).2)
  change ((Module.finrank k (T.relaxedSelmer S) : ℤ) -
      (Module.finrank k (T.relaxedDualSelmer S) : ℤ)) -
    ((Module.finrank k T.primalSelmer : ℤ) - (Module.finrank k T.dualSelmer : ℤ)) =
      (S.card : ℤ) at hec
  exact ⟨by omega, Submodule.one_le_finrank_iff.mp (by omega)⟩

/-- **Balanced Minimal Coincidence ($g = r$) and Irredundancy Corollary**
(`\label{cor:aps-balanced-coincidence-and-irredundancy}`). -/
theorem exists_balanced_taylor_wiles_auxiliary_prime_set {r : ℕ}
    (hSel : Module.finrank k T.primalSelmer = r) (hDual : Module.finrank k T.dualSelmer = r) :
    ∃ Q : Finset Places,
      (∀ q ∈ Q, q ∈ T.admissible ∧ p ^ N ∣ (T.normNat q - 1)) ∧
      Q.card = r ∧ T.relaxedDualSelmer Q = ⊥ ∧ Module.finrank k (T.relaxedSelmer Q) = r ∧
      (∀ q₀ ∈ Q, Module.finrank k (T.relaxedDualSelmer (Q.erase q₀)) = 1) := by
  rcases exists_taylor_wiles_auxiliary_prime_set T with
    ⟨Q, hQadm, hQcard, _, hbij, hKill, hRankEq⟩
  exact ⟨Q, hQadm, hQcard.trans hDual, hKill, hRankEq.trans hSel, fun q₀ hq₀ ↦
    (relaxedDualSelmer_erase_finrank_eq_one T Q (fun q hq ↦ (hQadm q hq).1) hbij hq₀).1⟩

end SelmerSpaceAPI

end CyclotomicInfinitudeAndSelmerSpace

/-! #### Functorial Window Poitou–Tate Complex and Infinite Patching Prime Towers -/

section WindowPoitouTateAndTowers

/-- Arithmetic level-$N$ Taylor–Wiles candidate tower refining `LevelCandidateSpace` with
`IsTaylorWilesPrimeMod p N` congruence primes and regular diagonal Frobenius data across $N \ge 1$
(`\label{def:aps-patching-tower-enlargement}`). -/
structure TaylorWilesLevelSpace (k : Type*) [Field k] (PrimeIdx : Type*)
    (DualSelmer : Type*) [AddCommGroup DualSelmer] [Module k DualSelmer] (p : ℕ) where
  /-- Underlying level-indexed Chebotarev candidate tower. -/
  levelCand : ChebotarevPrimeSieving.LevelCandidateSpace k PrimeIdx DualSelmer p
  /-- Regular diagonal Frobenius eigenvalues at level $N$ and prime index $q$. -/
  frobAt : ℕ → PrimeIdx → TraceZeroAdjoint.RegularDiagonalFrobenius k
  /-- Every admissible candidate at level $N \ge 1$ is a genuine Taylor–Wiles congruence prime. -/
  twPrime_of_admissible : ∀ ⦃N : ℕ⦄, 1 ≤ N →
    ∀ ⦃q : PrimeIdx⦄, q ∈ (levelCand.atLevel N).admissible →
      TraceZeroAdjoint.IsTaylorWilesPrimeMod p N (levelCand.normNat q)

/-- Primal localization `(Q → k) →ₗ[k] (Q → k × k)`, `u ↦ fun q ↦ (u q, 0)`
(`\label{def:aps-patching-tower-enlargement}`). -/
def killingWindowLoc (k : Type*) [Field k] {PrimeIdx : Type*} (Q : Finset PrimeIdx) :
    (Q → k) →ₗ[k] (Q → k × k) :=
  LinearMap.pi fun q ↦ (LinearMap.inl k k k).comp (LinearMap.proj q)

@[scoped simp] theorem killingWindowLoc_apply (k : Type*) [Field k] {PrimeIdx : Type*}
    (Q : Finset PrimeIdx) (u : Q → k) (q : Q) : killingWindowLoc k Q u q = (u q, 0) := rfl

/-- Dual localization `DualSelmer →ₗ[k] (Q → k × k)`, `ψ ↦ fun q ↦ (0, evalAt q.1 ψ)`
(`\label{def:aps-patching-tower-enlargement}`). -/
def killingWindowLocDual {k PrimeIdx DualSelmer : Type*} [Field k]
    [AddCommGroup DualSelmer] [Module k DualSelmer]
    (evalAt : PrimeIdx → (DualSelmer →ₗ[k] k)) (Q : Finset PrimeIdx) :
    DualSelmer →ₗ[k] (Q → k × k) :=
  LinearMap.pi fun q ↦ (LinearMap.inr k k k).comp (evalAt q.1)

@[scoped simp] theorem killingWindowLocDual_apply {k PrimeIdx DualSelmer : Type*} [Field k]
    [AddCommGroup DualSelmer] [Module k DualSelmer]
    (evalAt : PrimeIdx → (DualSelmer →ₗ[k] k)) (Q : Finset PrimeIdx) (ψ : DualSelmer) (q : Q) :
    killingWindowLocDual evalAt Q ψ q = (0, evalAt q.1 ψ) := rfl

/-- Balanced hyperbolic `PoitouTateLocalizationComplex` on a killing prime window $Q$ realizing
`DualSelmer` and `evalAt` (`\label{def:aps-patching-tower-enlargement}`). -/
def killingWindowComplex {k PrimeIdx DualSelmer : Type*} [Field k]
    [AddCommGroup DualSelmer] [Module k DualSelmer] [FiniteDimensional k DualSelmer]
    (evalAt : PrimeIdx → (DualSelmer →ₗ[k] k)) (Q : Finset PrimeIdx)
    (hBij : Function.Bijective (ChebotarevPrimeSieving.jointEval evalAt Q)) :
    GreenbergWilesDuality.PoitouTateLocalizationComplex k Q (Q → k) DualSelmer
      (fun _ ↦ k × k) (fun _ ↦ k × k) where
  P _ := GreenbergWilesDuality.hyperbolicLocalPairing k
  loc := killingWindowLoc k Q
  locDual := killingWindowLocDual evalAt Q
  range_locDual_eq_orthogonal := by
    have hLoc : LinearMap.range (killingWindowLoc k Q) =
        Submodule.pi Set.univ (fun _ : Q ↦ GreenbergWilesDuality.fstLine k) := by
      ext x
      rw [LinearMap.mem_range, Submodule.mem_pi]
      refine ⟨fun ⟨u, hu⟩ q _ ↦ ?_, fun hx ↦ ⟨fun q ↦ (x q).1, ?_⟩⟩
      · rw [← hu, killingWindowLoc_apply, GreenbergWilesDuality.mem_fstLine_iff]
      · ext q
        · rfl
        · exact (hx q (Set.mem_univ q)).symm
    have hDual : LinearMap.range (killingWindowLocDual evalAt Q) =
        Submodule.pi Set.univ (fun _ : Q ↦ GreenbergWilesDuality.sndLine k) := by
      ext y
      rw [LinearMap.mem_range, Submodule.mem_pi]
      refine ⟨fun ⟨ψ, hψ⟩ q _ ↦ ?_, fun hy ↦ ?_⟩
      · rw [← hψ, killingWindowLocDual_apply, GreenbergWilesDuality.mem_sndLine_iff]
      · rcases hBij.2 (fun q ↦ (y q).2) with ⟨ψ, hψ⟩
        refine ⟨ψ, ?_⟩
        ext q
        · exact (hy q (Set.mem_univ q)).symm
        · exact congrFun hψ q
    rw [hLoc, hDual, GreenbergWilesDuality.orthogonalOfGlobalSubspace_pi]
    simp only [GreenbergWilesDuality.orthogonalCond_fstLine]

/-- Base unramified Cartan-line condition family `fun _ ↦ fstLine k` on $Q$
(`\label{def:aps-patching-tower-enlargement}`). -/
def killingWindowBaseCond (k : Type*) [Field k] {PrimeIdx : Type*} (Q : Finset PrimeIdx) :
    ∀ _ : Q, Submodule k (k × k) :=
  fun _ ↦ GreenbergWilesDuality.fstLine k

/-- Every place of `killingWindowBaseCond` satisfies `IsCartanLocalCond`, and the base Selmer and
dual Selmer subspaces equal `⊤` (`\label{def:aps-patching-tower-enlargement}`). -/
theorem killingWindow_base_cartan_and_top {k PrimeIdx DualSelmer : Type*} [Field k]
    [AddCommGroup DualSelmer] [Module k DualSelmer] [FiniteDimensional k DualSelmer]
    (evalAt : PrimeIdx → (DualSelmer →ₗ[k] k))
    (Q : Finset PrimeIdx) (hBij : Function.Bijective (ChebotarevPrimeSieving.jointEval evalAt Q)) :
    (∀ q : Q, GreenbergWilesDuality.IsCartanLocalCond (killingWindowBaseCond k Q q)) ∧
      GreenbergWilesDuality.selmerSubspace (killingWindowComplex evalAt Q hBij)
        (killingWindowBaseCond k Q) = ⊤ ∧
      GreenbergWilesDuality.dualSelmerSubspace (killingWindowComplex evalAt Q hBij)
        (killingWindowBaseCond k Q) = ⊤ := by
  refine ⟨fun _ ↦ GreenbergWilesDuality.isCartanLocalCond_fstLine k,
    eq_top_iff.mpr fun u _ ↦ (GreenbergWilesDuality.mem_selmerSubspace _ _ u).mpr fun q ↦ rfl,
    eq_top_iff.mpr fun ψ _ ↦ (GreenbergWilesDuality.mem_dualSelmerSubspace _ _ ψ).mpr fun q ↦ ?_⟩
  change (0, evalAt q.1 ψ) ∈
    (GreenbergWilesDuality.hyperbolicLocalPairing k).orthogonalCond
      (GreenbergWilesDuality.fstLine k)
  rw [GreenbergWilesDuality.orthogonalCond_fstLine, GreenbergWilesDuality.mem_sndLine_iff]

/-- Relaxing `Finset.univ` on `killingWindowComplex` kills `dualSelmerSubspace` and realizes the
balanced minimal `g = r = Q.card` generator rank (`\label{thm:aps-patching-prime-tower}`). -/
theorem killingWindow_relax_univ_vanishes {k PrimeIdx DualSelmer : Type*} [Field k]
    [DecidableEq PrimeIdx] [AddCommGroup DualSelmer] [Module k DualSelmer]
    [FiniteDimensional k DualSelmer] (evalAt : PrimeIdx → (DualSelmer →ₗ[k] k))
    (Q : Finset PrimeIdx) (hCard : Q.card = Module.finrank k DualSelmer)
    (hBij : Function.Bijective (ChebotarevPrimeSieving.jointEval evalAt Q)) :
    GreenbergWilesDuality.dualSelmerSubspace (killingWindowComplex evalAt Q hBij)
      (GreenbergWilesDuality.relaxAtFinset (killingWindowBaseCond k Q) Finset.univ) = ⊥ ∧
    Module.finrank k (GreenbergWilesDuality.selmerSubspace (killingWindowComplex evalAt Q hBij)
      (GreenbergWilesDuality.relaxAtFinset (killingWindowBaseCond k Q) Finset.univ)) = Q.card := by
  let sys := killingWindowComplex evalAt Q hBij
  let L := killingWindowBaseCond k Q
  have hKill : GreenbergWilesDuality.dualSelmerSubspace sys
      (GreenbergWilesDuality.relaxAtFinset L Finset.univ) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro ψ hψ
    rcases (GreenbergWilesDuality.mem_dualSelmerSubspace_relaxAtFinset_iff
      sys L Finset.univ ψ).mp hψ with ⟨_, hZero⟩
    have hker : ChebotarevPrimeSieving.jointEval evalAt Q ψ = 0 :=
      funext fun q ↦ congrArg Prod.snd (hZero q (Finset.mem_univ q))
    exact hBij.1 (hker.trans (map_zero _).symm)
  rcases killingWindow_base_cartan_and_top evalAt Q hBij with ⟨hCartan, hSelTop, hDualTop⟩
  have hSelRank : Module.finrank k (GreenbergWilesDuality.selmerSubspace sys L) = Q.card := by
    rw [hSelTop, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have hDualRank : Module.finrank k (GreenbergWilesDuality.dualSelmerSubspace sys L) = Q.card := by
    rw [hDualTop, finrank_top, ← hCard]
  have hec := GreenbergWilesDuality.eulerChar_relaxAtFinset_sub_eq_card sys L Finset.univ
    (fun q _ ↦ (hCartan q).1) (fun q _ ↦ (hCartan q).2)
  rw [hKill, finrank_bot, hSelRank, hDualRank, Finset.card_univ, Fintype.card_coe] at hec
  dsimp only [sys, L] at hec
  exact ⟨hKill, by omega⟩

/-- **End-to-End Pairwise-Disjoint Taylor–Wiles Patching Prime Tower Theorem**
(Taylor–Wiles 1995, §1, Diamond 1997, §3) (`\label{thm:aps-patching-prime-tower}`). -/
theorem exists_taylor_wiles_patching_prime_tower {k PrimeIdx DualSelmer : Type*} [Field k]
    [DecidableEq PrimeIdx] [AddCommGroup DualSelmer] [Module k DualSelmer]
    [FiniteDimensional k DualSelmer] {p : ℕ} (T : TaylorWilesLevelSpace k PrimeIdx DualSelmer p) :
    ∃ Q_seq : ℕ → Finset PrimeIdx,
      Pairwise (fun m n ↦ Disjoint (Q_seq m) (Q_seq n)) ∧
      ∀ ⦃N : ℕ⦄, 1 ≤ N →
        (Q_seq N).card = Module.finrank k DualSelmer ∧
        (∀ q ∈ Q_seq N,
          p ^ N ∣ (T.levelCand.normNat q - 1) ∧
          (∃ htw : TraceZeroAdjoint.IsTaylorWilesPrimeMod p N (T.levelCand.normNat q),
            Function.Surjective (TraceZeroAdjoint.inertiaQuotientHom htw)) ∧
          Module.finrank k (TraceZeroAdjoint.frobeniusFixedSubspace (T.frobAt N q).unit) = 1) ∧
        ∃ hBij : Function.Bijective
            (ChebotarevPrimeSieving.jointEval (T.levelCand.atLevel N).evalAt (Q_seq N)),
          GreenbergWilesDuality.dualSelmerSubspace
            (killingWindowComplex (T.levelCand.atLevel N).evalAt (Q_seq N) hBij)
            (GreenbergWilesDuality.relaxAtFinset (killingWindowBaseCond k (Q_seq N)) Finset.univ) =
              ⊥ ∧
          Module.finrank k (GreenbergWilesDuality.selmerSubspace
            (killingWindowComplex (T.levelCand.atLevel N).evalAt (Q_seq N) hBij)
            (GreenbergWilesDuality.relaxAtFinset
              (killingWindowBaseCond k (Q_seq N)) Finset.univ)) =
            (Q_seq N).card := by
  rcases ChebotarevPrimeSieving.exists_pairwise_disjoint_killing_prime_sequence
      T.levelCand.atLevel with ⟨Q_seq, hDisj, hSeq⟩
  refine ⟨Q_seq, hDisj, fun {N} hN ↦ ?_⟩
  rcases hSeq N with ⟨hAdm, hCard, hBij⟩
  refine ⟨hCard, fun q hq ↦ ?_, hBij,
    killingWindow_relax_univ_vanishes (T.levelCand.atLevel N).evalAt (Q_seq N) hCard hBij⟩
  have htw := T.twPrime_of_admissible hN (hAdm q hq)
  exact ⟨htw.pow_dvd_pred, ⟨htw, TraceZeroAdjoint.inertiaQuotientHom_surjective htw⟩,
    TraceZeroAdjoint.finrank_frobeniusFixedSubspace_eq_one (T.frobAt N q)⟩

end WindowPoitouTateAndTowers

/-! ### Part 4: Concrete End-to-End Arithmetic Witnesses ($p = 5, 7, 3$) and Sharpness -/

section ConcreteWitnessesAndSharpness

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Explicit unit $2 \in (\mathbb{Z}/3\mathbb{Z})^\times$ for $(3, 1, 7)$
(`\label{thm:aps-concrete-p5-p7-witnesses}`). -/
def unitTwoZMod3 : (ZMod 3)ˣ := ⟨2, 2, by decide, by decide⟩

/-- Direct-head `RegularDiagonalFrobenius` witness over $\mathbb{F}_3$ ($\alpha = 1, \beta = 2$)
(`\label{thm:aps-concrete-p5-p7-witnesses}`). -/
def regularFrobeniusZMod3 : TraceZeroAdjoint.RegularDiagonalFrobenius (ZMod 3) :=
  ⟨1, unitTwoZMod3, by decide⟩

/-- Coordinate evaluation functional on the dual Selmer subspace of `lagrangianPoitouTateComplex`
(`\label{thm:aps-concrete-p5-p7-witnesses}`). -/
def lagrangianDualEval (k : Type*) [Field k] (m : ℕ) (S : Finset (Fin m)) (i : Fin m) :
    GreenbergWilesDuality.dualSelmerSubspace (GreenbergWilesDuality.lagrangianPoitouTateComplex k m)
      (GreenbergWilesDuality.activeCartanCond k m S) →ₗ[k] k where
  toFun ψ := ψ.1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Vanishing of `locDual` at place `i` on `lagrangianPoitouTateComplex` iff `lagrangianDualEval`
vanishes (`\label{thm:aps-concrete-p5-p7-witnesses}`). -/
lemma lagrangian_locDual_zero_iff_eval (k : Type*) [Field k] (m : ℕ)
    (S : Finset (Fin m)) (i : Fin m)
    (ψ : GreenbergWilesDuality.dualSelmerSubspace
      (GreenbergWilesDuality.lagrangianPoitouTateComplex k m)
      (GreenbergWilesDuality.activeCartanCond k m S)) :
    (GreenbergWilesDuality.lagrangianPoitouTateComplex k m).locDual ψ.1 i = 0 ↔
      lagrangianDualEval k m S i ψ = 0 := by
  change ((0 : k), ψ.1 i) = (0, 0) ↔ ψ.1 i = 0
  simp

/-- Nonzero classes in the Lagrangian dual Selmer group are separated on `S`
(`\label{thm:aps-concrete-p5-p7-witnesses}`). -/
lemma lagrangian_exists_eval_ne_zero (k : Type*) [Field k] (m : ℕ) (S : Finset (Fin m))
    {ψ : GreenbergWilesDuality.dualSelmerSubspace
      (GreenbergWilesDuality.lagrangianPoitouTateComplex k m)
      (GreenbergWilesDuality.activeCartanCond k m S)} (hψ : ψ ≠ 0) :
    ∃ q ∈ (↑S : Set (Fin m)), lagrangianDualEval k m S q ψ ≠ 0 := by
  by_contra hall
  push Not at hall
  refine hψ (Subtype.ext (funext fun i ↦ ?_))
  by_cases hi : i ∈ S
  · exact hall i hi
  · have heq := GreenbergWilesDuality.dualSelmerSubspace_lagrangian_relax_eq k m S ∅
    rw [GreenbergWilesDuality.relaxAtFinset_empty, Finset.sdiff_empty] at heq
    exact (GreenbergWilesDuality.mem_supportedSubspace_iff k S ψ.1).mp (heq ▸ ψ.2) i hi

/-- General constructor assembling a `TaylorWilesSelmerSpace` from `lagrangianPoitouTateComplex`
(`\label{thm:aps-concrete-p5-p7-witnesses}`). -/
def mkLagrangianSelmerSpace (k : Type*) [Field k] (p N m : ℕ) (S : Finset (Fin m))
    (normNat : Fin m → ℕ) (F : TraceZeroAdjoint.RegularDiagonalFrobenius k)
    (htw : ∀ q ∈ S, TraceZeroAdjoint.IsTaylorWilesPrimeMod p N (normNat q)) :
    TaylorWilesSelmerSpace k p N (Fin m) (Fin m → k) (Fin m → k)
      (fun _ ↦ k × k) (fun _ ↦ k × k) where
  complex := GreenbergWilesDuality.lagrangianPoitouTateComplex k m
  baseCond := GreenbergWilesDuality.activeCartanCond k m S
  admissible := (↑S : Set (Fin m))
  normNat := normNat
  frobAt _ := F
  evalAt := lagrangianDualEval k m S
  twPrime_of_admissible q hq := htw q hq
  cartan_of_admissible q _ := GreenbergWilesDuality.isCartanLocalCond_activeCartanCond k m S q
  locDual_eq_zero_iff_evalAt q _ ψ := lagrangian_locDual_zero_iff_eval k m S q ψ
  exists_admissible_eval_ne_zero _ hψ := lagrangian_exists_eval_ne_zero k m S hψ

/-- Concrete unconditional `TaylorWilesSelmerSpace` over $\mathbb{F}_5$ ($N = 2$, $r = 2$) at
primes $(101, 151, 251)$ (`\label{thm:aps-concrete-p5-p7-witnesses}`). -/
def zmod5RankTwoSelmerSpace :
    TaylorWilesSelmerSpace (ZMod 5) 5 2 (Fin 3) (Fin 3 → ZMod 5) (Fin 3 → ZMod 5)
      (fun _ ↦ ZMod 5 × ZMod 5) (fun _ ↦ ZMod 5 × ZMod 5) :=
  mkLagrangianSelmerSpace (ZMod 5) 5 2 3 ({0, 1} : Finset (Fin 3)) ![101, 151, 251]
    TraceZeroAdjoint.regularFrobeniusZMod5 fun q hq ↦ by
      fin_cases q
      · exact ⟨by norm_num, by decide, by norm_num, by decide, by decide⟩
      · exact ⟨by norm_num, by decide, by norm_num, by decide, by decide⟩
      · exfalso
        revert hq
        decide

/-- Concrete unconditional `TaylorWilesSelmerSpace` over $\mathbb{F}_7$ ($N = 1$, $r = 1$) at
primes $(29, 43)$ (`\label{thm:aps-concrete-p5-p7-witnesses}`). -/
def zmod7RankOneSelmerSpace :
    TaylorWilesSelmerSpace (ZMod 7) 7 1 (Fin 2) (Fin 2 → ZMod 7) (Fin 2 → ZMod 7)
      (fun _ ↦ ZMod 7 × ZMod 7) (fun _ ↦ ZMod 7 × ZMod 7) :=
  mkLagrangianSelmerSpace (ZMod 7) 7 1 2 ({0} : Finset (Fin 2)) ![29, 43]
    TraceZeroAdjoint.regularFrobeniusZMod7 fun q hq ↦ by
      fin_cases q
      · exact ⟨by norm_num, by decide, by norm_num, by decide, by decide⟩
      · exfalso
        revert hq
        decide

/-- Concrete unconditional `TaylorWilesSelmerSpace` over $\mathbb{F}_3$ ($N = 1$, $r = 1$) at
primes $(7, 13)$ (`\label{thm:aps-concrete-p5-p7-witnesses}`). -/
def zmod3RankOneSelmerSpace :
    TaylorWilesSelmerSpace (ZMod 3) 3 1 (Fin 2) (Fin 2 → ZMod 3) (Fin 2 → ZMod 3)
      (fun _ ↦ ZMod 3 × ZMod 3) (fun _ ↦ ZMod 3 × ZMod 3) :=
  mkLagrangianSelmerSpace (ZMod 3) 3 1 2 ({0} : Finset (Fin 2)) ![7, 13]
    regularFrobeniusZMod3 fun q hq ↦ by
      fin_cases q
      · exact TraceZeroAdjoint.isTaylorWilesPrimeMod_three_one_seven
      · exfalso
        revert hq
        decide

/-- Arithmetic `ChebotarevCandidateSpace` over $\mathbb{Z}/p\mathbb{Z}$ whose admissible candidates
are genuine primes satisfying $p^{\max(N, 1)} \mid (q - 1)$
(`\label{thm:aps-concrete-p5-p7-witnesses}`). -/
def primePowArithmeticCandidateSpace (p r N : ℕ) [Fact (Nat.Prime p)] :
    ChebotarevPrimeSieving.ChebotarevCandidateSpace (ZMod p) (ℕ × Fin r) (Fin r → ZMod p) where
  admissible := {qi : ℕ × Fin r | TraceZeroAdjoint.IsTaylorWilesPrimeMod p (max N 1) qi.1}
  evalAt qi := LinearMap.proj qi.2
  exists_admissible_notMem_ne_zero ψ hψ B := by
    have hex : ∃ i : Fin r, ψ i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hψ (funext hall)
    rcases hex with ⟨i, hi⟩
    rcases exists_gt_isTaylorWilesPrimeMod (Fact.out : Nat.Prime p) (le_max_right N 1)
        (B.sup Prod.fst + 1) with ⟨q, hMq, htw⟩
    refine ⟨(q, i), htw, fun hmem ↦ ?_, hi⟩
    have hle : q ≤ B.sup Prod.fst := Finset.le_sup (f := Prod.fst) hmem
    omega

/-- Unconditional `TaylorWilesLevelSpace` over $\mathbb{Z}/p\mathbb{Z}$ of rank $r$
(`\label{thm:aps-concrete-p5-p7-witnesses}`). -/
def primePowTaylorWilesLevelSpace (p r : ℕ) [Fact (Nat.Prime p)]
    (F : TraceZeroAdjoint.RegularDiagonalFrobenius (ZMod p)) :
    TaylorWilesLevelSpace (ZMod p) (ℕ × Fin r) (Fin r → ZMod p) p where
  levelCand :=
    { normNat := Prod.fst
      atLevel := fun N ↦ primePowArithmeticCandidateSpace p r N
      pow_dvd_norm_sub_one := fun N qi hqi ↦ by
        rcases eq_or_ne N 0 with rfl | hN0
        · simp
        · have hmax : max N 1 = N := max_eq_left (Nat.one_le_iff_ne_zero.mpr hN0)
          have htw : TraceZeroAdjoint.IsTaylorWilesPrimeMod p (max N 1) qi.1 := hqi
          rw [hmax] at htw
          exact htw.pow_dvd_pred }
  frobAt _ _ := F
  twPrime_of_admissible {N} hN qi hqi := by
    have hmax : max N 1 = N := max_eq_left hN
    have htw : TraceZeroAdjoint.IsTaylorWilesPrimeMod p (max N 1) qi.1 := hqi
    rwa [hmax] at htw

/-- Concrete unconditional `TaylorWilesLevelSpace` tower over $\mathbb{F}_5$ ($p = 5$, $r = 2$)
(`\label{thm:aps-concrete-p5-p7-witnesses}`). -/
def zmod5RankTwoLevelSpace : TaylorWilesLevelSpace (ZMod 5) (ℕ × Fin 2) (Fin 2 → ZMod 5) 5 :=
  primePowTaylorWilesLevelSpace 5 2 TraceZeroAdjoint.regularFrobeniusZMod5

/-- Concrete unconditional `TaylorWilesLevelSpace` tower over $\mathbb{F}_7$ ($p = 7$, $r = 2$)
(`\label{thm:aps-concrete-p5-p7-witnesses}`). -/
def zmod7RankTwoLevelSpace : TaylorWilesLevelSpace (ZMod 7) (ℕ × Fin 2) (Fin 2 → ZMod 7) 7 :=
  primePowTaylorWilesLevelSpace 7 2 TraceZeroAdjoint.regularFrobeniusZMod7

/-- **Concrete End-to-End $p = 5$ Synthesis Witness (`r = 2`, `N = 2`, primes `101, 151`)**
(`\label{thm:aps-concrete-p5-p7-witnesses}`). -/
theorem witness_end_to_end_p5_rank2_level2 :
    ChebotarevPrimeSieving.IsIrreducibleRep (CocyclesBigImage.adZeroTwistedRep (ZMod 5)) ∧
    Subsingleton (CocyclesBigImage.FirstCohomology
      (adZeroTwistedProdRep (ZMod 5) (Multiplicative (ZMod (5 ^ 2))))) ∧
    Function.Surjective
      (TraceZeroAdjoint.inertiaQuotientHom
        TraceZeroAdjoint.isTaylorWilesPrimeMod_five_two_oneHundredOne) ∧
    (∃ Q : Finset (Fin 3), Q.card = 2 ∧ zmod5RankTwoSelmerSpace.relaxedDualSelmer Q = ⊥ ∧
      Module.finrank (ZMod 5) (zmod5RankTwoSelmerSpace.relaxedSelmer Q) = 2 ∧
      ∀ q₀ ∈ Q,
        Module.finrank (ZMod 5) (zmod5RankTwoSelmerSpace.relaxedDualSelmer (Q.erase q₀)) = 1) ∧
    (∃ Q_seq : ℕ → Finset (ℕ × Fin 2), Pairwise (fun m n ↦ Disjoint (Q_seq m) (Q_seq n)) ∧
      ∀ ⦃N : ℕ⦄, 1 ≤ N → (Q_seq N).card = 2 ∧ ∀ q ∈ Q_seq N, 5 ^ N ∣ (q.1 - 1)) := by
  have hSel : Module.finrank (ZMod 5) zmod5RankTwoSelmerSpace.primalSelmer = 2 :=
    (GreenbergWilesDuality.finrank_selmerSubspace_lagrangian_base
      (ZMod 5) 3 ({0, 1} : Finset (Fin 3))).trans (by decide)
  have hDual : Module.finrank (ZMod 5) zmod5RankTwoSelmerSpace.dualSelmer = 2 :=
    (GreenbergWilesDuality.finrank_dualSelmerSubspace_lagrangian_base
      (ZMod 5) 3 ({0, 1} : Finset (Fin 3))).trans (by decide)
  rcases exists_balanced_taylor_wiles_auxiliary_prime_set zmod5RankTwoSelmerSpace hSel hDual with
    ⟨Q, _, hQcard, hKill, hRelSel, hErase⟩
  rcases exists_taylor_wiles_patching_prime_tower zmod5RankTwoLevelSpace with ⟨Q_seq, hDisj, hTower⟩
  have hFin2 : Module.finrank (ZMod 5) (Fin 2 → ZMod 5) = 2 :=
    (Module.finrank_fintype_fun_eq_card (ZMod 5)).trans (Fintype.card_fin 2)
  refine ⟨isIrreducibleRep_adZeroTwisted (ZMod 5) (by decide),
    h1_gl2_prod_adZeroTwisted_subsingleton 5 (le_refl 5) (Multiplicative (ZMod (5 ^ 2))),
    TraceZeroAdjoint.inertiaQuotientHom_surjective
      TraceZeroAdjoint.isTaylorWilesPrimeMod_five_two_oneHundredOne,
    ⟨Q, hQcard, hKill, hRelSel, hErase⟩, ⟨Q_seq, hDisj, fun {N} hN ↦ ?_⟩⟩
  rcases hTower hN with ⟨hCardN, hMemN, _⟩
  exact ⟨hCardN.trans hFin2, fun q hq ↦ (hMemN q hq).1⟩

/-- **Concrete End-to-End $p = 7$ and $(3, 1, 7)$ Synthesis Witness**
(`\label{thm:aps-concrete-p5-p7-witnesses}`). -/
theorem witness_end_to_end_p7_and_p3 :
    ChebotarevPrimeSieving.IsIrreducibleRep (CocyclesBigImage.adZeroTwistedRep (ZMod 7)) ∧
    Subsingleton (CocyclesBigImage.FirstCohomology
      (adZeroTwistedProdRep (ZMod 7) (Multiplicative (ZMod 7)))) ∧
    (∃ Q₇ : Finset (Fin 2), Q₇.card = 1 ∧ zmod7RankOneSelmerSpace.relaxedDualSelmer Q₇ = ⊥ ∧
      Module.finrank (ZMod 7) (zmod7RankOneSelmerSpace.relaxedSelmer Q₇) = 1) ∧
    (∃ Q₃ : Finset (Fin 2), Q₃.card = 1 ∧
      (∀ q ∈ Q₃, 3 ∣ (zmod3RankOneSelmerSpace.normNat q - 1)) ∧
      zmod3RankOneSelmerSpace.relaxedDualSelmer Q₃ = ⊥ ∧
      Module.finrank (ZMod 3) (zmod3RankOneSelmerSpace.relaxedSelmer Q₃) = 1) ∧
    (∃ Q_seq : ℕ → Finset (ℕ × Fin 2), Pairwise (fun m n ↦ Disjoint (Q_seq m) (Q_seq n)) ∧
      ∀ ⦃N : ℕ⦄, 1 ≤ N → (Q_seq N).card = 2 ∧ ∀ q ∈ Q_seq N, 7 ^ N ∣ (q.1 - 1)) := by
  have hSel7 : Module.finrank (ZMod 7) zmod7RankOneSelmerSpace.primalSelmer = 1 :=
    (GreenbergWilesDuality.finrank_selmerSubspace_lagrangian_base
      (ZMod 7) 2 ({0} : Finset (Fin 2))).trans (by decide)
  have hDual7 : Module.finrank (ZMod 7) zmod7RankOneSelmerSpace.dualSelmer = 1 :=
    (GreenbergWilesDuality.finrank_dualSelmerSubspace_lagrangian_base
      (ZMod 7) 2 ({0} : Finset (Fin 2))).trans (by decide)
  have hSel3 : Module.finrank (ZMod 3) zmod3RankOneSelmerSpace.primalSelmer = 1 :=
    (GreenbergWilesDuality.finrank_selmerSubspace_lagrangian_base
      (ZMod 3) 2 ({0} : Finset (Fin 2))).trans (by decide)
  have hDual3 : Module.finrank (ZMod 3) zmod3RankOneSelmerSpace.dualSelmer = 1 :=
    (GreenbergWilesDuality.finrank_dualSelmerSubspace_lagrangian_base
      (ZMod 3) 2 ({0} : Finset (Fin 2))).trans (by decide)
  rcases exists_balanced_taylor_wiles_auxiliary_prime_set zmod7RankOneSelmerSpace hSel7 hDual7 with
    ⟨Q₇, _, hCard7, hKill7, hRel7, _⟩
  rcases exists_balanced_taylor_wiles_auxiliary_prime_set zmod3RankOneSelmerSpace hSel3 hDual3 with
    ⟨Q₃, hAdm3, hCard3, hKill3, hRel3, _⟩
  rcases exists_taylor_wiles_patching_prime_tower zmod7RankTwoLevelSpace with ⟨Q_seq, hDisj, hTower⟩
  have hFin2 : Module.finrank (ZMod 7) (Fin 2 → ZMod 7) = 2 :=
    (Module.finrank_fintype_fun_eq_card (ZMod 7)).trans (Fintype.card_fin 2)
  refine ⟨isIrreducibleRep_adZeroTwisted (ZMod 7) (by decide),
    h1_gl2_prod_adZeroTwisted_subsingleton 7 (by decide) (Multiplicative (ZMod 7)),
    ⟨Q₇, hCard7, hKill7, hRel7⟩,
    ⟨Q₃, hCard3, fun q hq ↦ by simpa using (hAdm3 q hq).2, hKill3, hRel3⟩,
    ⟨Q_seq, hDisj, fun {N} hN ↦ ?_⟩⟩
  rcases hTower hN with ⟨hCardN, hMemN, _⟩
  exact ⟨hCardN.trans hFin2, fun q hq ↦ (hMemN q hq).1⟩

/-! #### End-to-End Hypothesis-Sharpness Counterexamples -/

/-- **Sharpness Counterexample 1 (Big-Image Failure at $p = 3$ and on Trivial $p$-Groups)**
(`\label{thm:aps-sharpness-counterexamples}`). -/
theorem sharpness_big_image_failure_p3_and_trivial_pgroup :
    (∀ z ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)),
      CocyclesBigImage.adZeroTwistedRep (ZMod 3) z = 1 ∧
        ¬ Function.Bijective ⇑((CocyclesBigImage.adZeroTwistedRep (ZMod 3) z).toLinearMap -
          LinearMap.id (R := ZMod 3) (M := CocyclesBigImage.TracelessMatTwo (ZMod 3)))) ∧
    Module.finrank (ZMod 5)
      (CocyclesBigImage.FirstCohomology
        (CocyclesBigImage.trivialRep (Multiplicative (ZMod 5)) (ZMod 5) (ZMod 5))) = 1 :=
  ⟨fun _ hz ↦ CocyclesBigImage.p_eq_three_gl2_all_center_trivial hz,
    (CocyclesBigImage.trivial_action_p_group_h1_nontrivial 5).2.2.2⟩

/-- **Sharpness Counterexample 2 (Scalar Frobenius $\alpha = \beta$ and Non-Congruence Twist)**
(`\label{thm:aps-sharpness-counterexamples}`). -/
theorem sharpness_scalar_frobenius_and_noncongruence :
    (∀ α : (ZMod 5)ˣ,
      Module.finrank (ZMod 5)
        (TraceZeroAdjoint.frobeniusFixedSubspace (TraceZeroAdjoint.diagUnit α α)) = 3 ∧
      Module.finrank (ZMod 5)
        (TraceZeroAdjoint.frobeniusImageSubspace (TraceZeroAdjoint.diagUnit α α)) = 0) ∧
    Module.finrank (ZMod 5)
      (TraceZeroAdjoint.tateTwistedFixedSubspace TraceZeroAdjoint.unitTwoZMod5
        TraceZeroAdjoint.regularFrobeniusZMod5.unit) = 0 :=
  ⟨fun α ↦ ⟨TraceZeroAdjoint.scalar_frobenius_fixed_finrank_eq_three (ZMod 5) α,
      TraceZeroAdjoint.scalar_frobenius_image_finrank_eq_zero (ZMod 5) α⟩,
    TraceZeroAdjoint.non_tw_prime_tateTwisted_fixed_finrank_eq_zero⟩

/-- **Sharpness Counterexample 3 (Fewer Primes $|Q| < r$ and Redundant Primes at $p = 5$)**
(`\label{thm:aps-sharpness-counterexamples}`). -/
theorem sharpness_insufficient_or_redundant_primes_zmod5 :
    let Q₁ : Finset (Fin 3) := {0}
    let Q_bad : Finset (Fin 3) := {0, 2}
    Q₁.card < Module.finrank (ZMod 5) zmod5RankTwoSelmerSpace.dualSelmer ∧
      zmod5RankTwoSelmerSpace.relaxedDualSelmer Q₁ ≠ ⊥ ∧ Q_bad.card = 2 ∧
      TraceZeroAdjoint.IsTaylorWilesPrimeMod 5 2 (zmod5RankTwoSelmerSpace.normNat 2) ∧
      zmod5RankTwoSelmerSpace.relaxedDualSelmer Q_bad ≠ ⊥ ∧
      Module.finrank (ZMod 5) (zmod5RankTwoSelmerSpace.relaxedSelmer Q_bad) = 3 := by
  intro Q₁ Q_bad
  have hDual : Module.finrank (ZMod 5) zmod5RankTwoSelmerSpace.dualSelmer = 2 :=
    (GreenbergWilesDuality.finrank_dualSelmerSubspace_lagrangian_base
      (ZMod 5) 3 ({0, 1} : Finset (Fin 3))).trans (by decide)
  have hLt : Q₁.card < Module.finrank (ZMod 5) zmod5RankTwoSelmerSpace.dualSelmer := by
    rw [hDual]
    decide
  have hQ1NeBot := (cannot_kill_relaxedDualSelmer_of_card_lt zmod5RankTwoSelmerSpace Q₁
    (fun q _ ↦ GreenbergWilesDuality.isCartanLocalCond_activeCartanCond
      (ZMod 5) 3 ({0, 1} : Finset (Fin 3)) q) hLt).2
  have hBadDualDim :
      Module.finrank (ZMod 5) (zmod5RankTwoSelmerSpace.relaxedDualSelmer Q_bad) = 1 :=
    (GreenbergWilesDuality.finrank_dualSelmerSubspace_lagrangian_relax
      (ZMod 5) 3 ({0, 1} : Finset (Fin 3)) Q_bad).trans (by decide)
  have hBadSelDim :
      Module.finrank (ZMod 5) (zmod5RankTwoSelmerSpace.relaxedSelmer Q_bad) = 3 :=
    (GreenbergWilesDuality.finrank_selmerSubspace_lagrangian_relax
      (ZMod 5) 3 ({0, 1} : Finset (Fin 3)) Q_bad).trans (by decide)
  refine ⟨hLt, hQ1NeBot, by decide, ?_, Submodule.one_le_finrank_iff.mp (by omega), hBadSelDim⟩
  change TraceZeroAdjoint.IsTaylorWilesPrimeMod 5 2 251
  exact ⟨by norm_num, by decide, by norm_num, by decide, by decide⟩

end ConcreteWitnessesAndSharpness

end NumberTheory.GaloisRepresentations.AuxiliaryPrimeSystem

end
