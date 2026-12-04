module

public import PaperLib.NumberTheory.UnitaryShimura.HermitianSpace
public import PaperLib.NumberTheory.UnitaryShimura.ZeroLocusLattice
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Reductive Dual Pairs and the Unitary Doubling Seesaw in a Symplectic Space

Algebraic foundations of the symplectic-unitary doubling seesaw underlying the pullback of Siegel
Eisenstein series and the Rallis inner product formula (S. Kudla 1984, J.-S. Li 1992, §2,
E. Lapid & S. Rallis 2005, §2):

1. Tensor sesquilinear form `tensorSesqForm` and nondegenerate `tensorHermitianSpace` on
   `V ⊗[K] W`, together with the rational trace-symplectic form `dualPairSymplectic` attached to a
   skew-conjugate scalar `δ ∈ K` (`σ δ = -δ`, `δ ≠ 0`).
2. Symplectic automorphisms `PreservesSymplecticForm` and the mutually commuting reductive dual
   pair `(U(V), U(W))` acting via `leftDualAct` and `rightDualAct`.
3. Doubled Hermitian and symplectic spaces `doubledHermitianSpace` and `doubledSymplectic`, the
   three canonical seesaw equivalences `seesawSplitLeft`, `seesawSplitRight`, and `seesawSwitch`,
   symplectic isometry compatibility, Kudla seesaw action reciprocity
   `seesaw_intertwining_identity`, and maximal isotropic (Lagrangian) diagonal polarization
   transport `seesawSwitch_maps_diagPolarization`.
4. Explicit instantiation over `K = ℚ(√-3)` (`UnitaryShimura.QuadNeg3`) on signature-`(1, 1)` and
   rank-one Hermitian spaces, plus sharpness of `σ δ = -δ` via
   `not_alternating_dualPairSymplectic_of_fixed_delta`.

## Main declarations

* `tensorSesqForm`, `tensorHermitianSpace`:
  $K$-sesquilinear tensor form and nondegenerate tensor Hermitian space on $V \otimes_K W$.
* `dualPairSymplectic`, `dualPairSymplectic_skew`, `dualPairSymplectic_self_eq_zero`,
  `dualPairSymplectic_tmul_nondegenerate`, `dualPairSymplectic_nondegenerate`:
  rational trace-symplectic form $\mathrm{Tr}_{K/\mathbb{Q}}(h_{V \otimes W}(x, y) / \delta)$,
  skew-symmetry, alternatingness, and nondegeneracy.
* `PreservesSymplecticForm`, `leftDualAct`, `rightDualAct`, `leftDualAct_comm_rightDualAct`:
  reductive dual pair embeddings $(U(V), U(W)) \subset \mathrm{Sp}(\mathbb{W})$ and elementwise
  commutativity.
* `doubledHermitianSpace`, `doubledSymplectic`, `seesawSplitLeft`, `seesawSplitRight`,
  `seesawSwitch`, `seesawSwitch_preserves_symplectic`, `seesaw_intertwining_identity`,
  `seesawSwitch_maps_diagPolarization`:
  the unitary doubling seesaw diagram, symplectic isometries, Kudla action reciprocity, and
  Lagrangian polarization transport.
* `unitRankOneSpace`, `quadNeg3_dualPair_witness`,
  `not_alternating_dualPairSymplectic_of_fixed_delta`:
  concrete $\mathbb{Q}(\sqrt{-3})$ witness and sharpness of $\sigma(\delta) = -\delta$.
-/

@[expose] public section

open scoped TensorProduct NumberField

namespace UnitaryShimura.SeesawPetersson.SymplecticSeesaw

/-! ### 1. Tensor Hermitian Space and Rational Trace-Symplectic Form on $V \otimes_K W$ -/

section TensorHermitianAndSymplectic

variable {K : Type*} [Field K] [Algebra ℚ K] {σ : K ≃ₐ[ℚ] K}
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {W : Type*} [AddCommGroup W] [Module K W]

/-- The $K$-sesquilinear form on $V \otimes_K W$ induced by Hermitian spaces `HV` and `HW`,
satisfying $h_{V \otimes W}(v \otimes w, v' \otimes w') = h_V(v, v') h_W(w, w')$
(`\label{def:us-ss-tensor-sesq}`). -/
def tensorSesqForm (HV : HermitianSpace K σ V) (HW : HermitianSpace K σ W) :
    (V ⊗[K] W) →ₗ[K] (V ⊗[K] W) →ₛₗ[(σ : K →+* K)] K :=
  let rightBilin (v : V) (w : W) :
      V →ₛₗ[(σ : K →+* K)] W →ₛₗ[(σ : K →+* K)] K :=
    { toFun := fun v' ↦
        { toFun := fun w' ↦ HV.form v v' * HW.form w w'
          map_add' := fun w₁' w₂' ↦ by
            rw [map_add, mul_add]
          map_smul' := fun b w' ↦ by
            rw [HW.form_smul_right, smul_eq_mul]
            change HV.form v v' * (σ b * HW.form w w') = σ b * (HV.form v v' * HW.form w w')
            ring }
      map_add' := fun v₁' v₂' ↦ by
        refine LinearMap.ext fun w' ↦ ?_
        change HV.form v (v₁' + v₂') * HW.form w w' =
          HV.form v v₁' * HW.form w w' + HV.form v v₂' * HW.form w w'
        rw [map_add, add_mul]
      map_smul' := fun a v' ↦ by
        refine LinearMap.ext fun w' ↦ ?_
        change HV.form v (a • v') * HW.form w w' = σ a * (HV.form v v' * HW.form w w')
        rw [HV.form_smul_right]
        ring }
  TensorProduct.lift
    ({ toFun := fun v ↦
        { toFun := fun w ↦ TensorProduct.lift (rightBilin v w)
          map_add' := fun w₁ w₂ ↦
            TensorProduct.ext' fun v' w' ↦ by
              change HV.form v v' * HW.form (w₁ + w₂) w' =
                HV.form v v' * HW.form w₁ w' + HV.form v v' * HW.form w₂ w'
              rw [map_add, LinearMap.add_apply, mul_add]
          map_smul' := fun c w ↦
            TensorProduct.ext' fun v' w' ↦ by
              change HV.form v v' * HW.form (c • w) w' =
                c * (HV.form v v' * HW.form w w')
              rw [HW.form_smul_left]
              ring }
       map_add' := fun v₁ v₂ ↦
        LinearMap.ext fun w ↦
          TensorProduct.ext' fun v' w' ↦ by
            change HV.form (v₁ + v₂) v' * HW.form w w' =
              HV.form v₁ v' * HW.form w w' + HV.form v₂ v' * HW.form w w'
            rw [map_add, LinearMap.add_apply, add_mul]
       map_smul' := fun c v ↦
        LinearMap.ext fun w ↦
          TensorProduct.ext' fun v' w' ↦ by
            change HV.form (c • v) v' * HW.form w w' =
              c * (HV.form v v' * HW.form w w')
            rw [HV.form_smul_left]
            ring } : V →ₗ[K] W →ₗ[K] ((V ⊗[K] W) →ₛₗ[(σ : K →+* K)] K))

/-- Evaluation of `tensorSesqForm` on pure tensors (`\label{def:us-ss-tensor-sesq}`). -/
@[scoped simp] theorem tensorSesqForm_tmul (HV : HermitianSpace K σ V) (HW : HermitianSpace K σ W)
    (v v' : V) (w w' : W) :
    tensorSesqForm HV HW (v ⊗ₜ[K] w) (v' ⊗ₜ[K] w') = HV.form v v' * HW.form w w' := rfl

/-- Scalar linearity in the first slot of `tensorSesqForm`. -/
theorem tensorSesqForm_smul_left (HV : HermitianSpace K σ V) (HW : HermitianSpace K σ W)
    (a : K) (x y : V ⊗[K] W) :
    tensorSesqForm HV HW (a • x) y = a * tensorSesqForm HV HW x y := by
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- $\sigma$-semilinearity in the second slot of `tensorSesqForm`. -/
theorem tensorSesqForm_smul_right (HV : HermitianSpace K σ V) (HW : HermitianSpace K σ W)
    (a : K) (x y : V ⊗[K] W) :
    tensorSesqForm HV HW x (a • y) = σ a * tensorSesqForm HV HW x y := by
  rw [map_smulₛₗ, smul_eq_mul]
  rfl

/-- Hermitian symmetry $h_{V \otimes W}(y, x) = \sigma(h_{V \otimes W}(x, y))$ on $V \otimes_K W$
(`\label{thm:us-ss-tensor-hermitian}`). -/
theorem tensorSesqForm_symm (HV : HermitianSpace K σ V) (HW : HermitianSpace K σ W)
    (x y : V ⊗[K] W) :
    tensorSesqForm HV HW y x = σ (tensorSesqForm HV HW x y) := by
  induction x using TensorProduct.inductionOn with
  | tmul v w =>
    induction y using TensorProduct.inductionOn with
    | tmul v' w' =>
      rw [tensorSesqForm_tmul, tensorSesqForm_tmul, HV.symm v v', HW.symm w w', map_mul]
    | add y₁ y₂ ih₁ ih₂ =>
      rw [map_add, LinearMap.add_apply, map_add, map_add, ih₁, ih₂]
  | add x₁ x₂ ih₁ ih₂ =>
    rw [map_add, map_add, LinearMap.add_apply, map_add, ih₁, ih₂]

private lemma exists_form_zero_and_ne_zero_of_notMem_span (HV : HermitianSpace K σ V) :
    ∀ (m : ℕ) (u : Fin m → V) {v₀ : V},
      v₀ ∉ Submodule.span K (Set.range u) →
      ∃ v' : V, (∀ j : Fin m, HV.form (u j) v' = 0) ∧ HV.form v₀ v' ≠ 0
  | 0, u, v₀, hv₀ => by
    have hv0_ne : v₀ ≠ 0 := by
      intro h0
      apply hv₀
      rw [h0]
      exact Submodule.zero_mem _
    have hex : ∃ y : V, HV.form v₀ y ≠ 0 := by
      by_contra hnone
      apply hv0_ne
      refine HV.nondegenerate v₀ fun y ↦ ?_
      by_contra hy
      exact hnone ⟨y, hy⟩
    obtain ⟨v', hv'⟩ := hex
    exact ⟨v', fun j ↦ Fin.elim0 j, hv'⟩
  | m + 1, u, v₀, hv₀ => by
    let uTail : Fin m → V := fun j ↦ u j.succ
    have hrange_le : Set.range uTail ⊆ Set.range u := by
      rintro _ ⟨j, rfl⟩
      exact ⟨j.succ, rfl⟩
    by_cases hu0 : u 0 ∈ Submodule.span K (Set.range uTail)
    · have hv0_tail : v₀ ∉ Submodule.span K (Set.range uTail) :=
        fun hmem ↦ hv₀ (Submodule.span_mono hrange_le hmem)
      obtain ⟨v', hv'_tail, hv'_ne⟩ :=
        exists_form_zero_and_ne_zero_of_notMem_span HV m uTail hv0_tail
      refine ⟨v', fun i ↦ ?_, hv'_ne⟩
      refine Fin.cases ?_ hv'_tail i
      let kerMap : V →ₗ[K] K :=
        { toFun := fun x ↦ HV.form x v'
          map_add' := fun x₁ x₂ ↦ by rw [map_add, LinearMap.add_apply]
          map_smul' := fun c x ↦ HV.form_smul_left c x v' }
      have hker : Submodule.span K (Set.range uTail) ≤ LinearMap.ker kerMap := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        exact hv'_tail j
      exact hker hu0
    · obtain ⟨y₀, hy₀_tail, hy₀_ne⟩ :=
        exists_form_zero_and_ne_zero_of_notMem_span HV m uTail hu0
      let c₀ : K := HV.form (u 0) y₀
      have hc₀ : c₀ ≠ 0 := hy₀_ne
      let a₀ : K := HV.form v₀ y₀ / c₀
      let v0' : V := v₀ - a₀ • u 0
      have hv0'_notMem : v0' ∉ Submodule.span K (Set.range uTail) := by
        intro hmem
        apply hv₀
        have h1 : v0' ∈ Submodule.span K (Set.range u) :=
          Submodule.span_mono hrange_le hmem
        have h2 : a₀ • u 0 ∈ Submodule.span K (Set.range u) :=
          Submodule.smul_mem _ a₀ (Submodule.subset_span ⟨0, rfl⟩)
        have hsum : v0' + a₀ • u 0 = v₀ := sub_add_cancel v₀ (a₀ • u 0)
        rw [← hsum]
        exact Submodule.add_mem _ h1 h2
      obtain ⟨z, hz_tail, hz_ne⟩ :=
        exists_form_zero_and_ne_zero_of_notMem_span HV m uTail hv0'_notMem
      let b₀ : K := σ.symm (HV.form (u 0) z / c₀)
      let v' : V := z - b₀ • y₀
      have hσb₀ : σ b₀ = HV.form (u 0) z / c₀ := σ.apply_symm_apply _
      refine ⟨v', fun i ↦ ?_, ?_⟩
      · refine Fin.cases ?_ (fun j ↦ ?_) i
        · change HV.form (u 0) (z - b₀ • y₀) = 0
          rw [map_sub, HV.form_smul_right, hσb₀]
          change HV.form (u 0) z - (HV.form (u 0) z / c₀) * c₀ = 0
          rw [div_mul_cancel₀ _ hc₀, sub_self]
        · change HV.form (uTail j) (z - b₀ • y₀) = 0
          rw [map_sub, HV.form_smul_right, hz_tail j, hy₀_tail j, mul_zero, sub_self]
      · have heval : HV.form v₀ v' = HV.form v0' z := by
          change HV.form v₀ (z - b₀ • y₀) = HV.form (v₀ - a₀ • u 0) z
          rw [map_sub, HV.form_smul_right, hσb₀, map_sub, LinearMap.sub_apply, HV.form_smul_left]
          dsimp only [a₀, c₀]
          field_simp [hc₀]
        rw [heval]
        exact hz_ne

private lemma sum_tmul_eq_zero_of_tensorSesqForm_eq_zero
    (HV : HermitianSpace K σ V) (HW : HermitianSpace K σ W) :
    ∀ (r : ℕ) (vs : Fin r → V) (ws : Fin r → W),
      (∀ (v' : V) (w' : W),
        tensorSesqForm HV HW (∑ i : Fin r, vs i ⊗ₜ[K] ws i) (v' ⊗ₜ[K] w') = 0) →
      (∑ i : Fin r, vs i ⊗ₜ[K] ws i) = 0
  | 0, vs, ws, _ => by
    simp
  | r + 1, vs, ws, h_orth => by
    let vsTail : Fin r → V := fun j ↦ vs j.succ
    let wsTail : Fin r → W := fun j ↦ ws j.succ
    by_cases hv0 : vs 0 ∈ Submodule.span K (Set.range vsTail)
    · rw [Submodule.mem_span_range_iff_exists_fun K] at hv0
      obtain ⟨c, hc⟩ := hv0
      let ws' : Fin r → W := fun j ↦ c j • ws 0 + wsTail j
      have hrewrite :
          (∑ i : Fin (r + 1), vs i ⊗ₜ[K] ws i) = ∑ j : Fin r, vsTail j ⊗ₜ[K] ws' j := by
        have hsum_tmul :
            (∑ j : Fin r, c j • vsTail j) ⊗ₜ[K] ws 0 =
              ∑ j : Fin r, (c j • vsTail j) ⊗ₜ[K] ws 0 :=
          map_sum ((TensorProduct.mk K V W).flip (ws 0)) _ _
        rw [Fin.sum_univ_succ, ← hc, hsum_tmul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [TensorProduct.smul_tmul, ← TensorProduct.tmul_add]
      rw [hrewrite]
      refine sum_tmul_eq_zero_of_tensorSesqForm_eq_zero HV HW r vsTail ws' ?_
      intro v' w'
      rw [← hrewrite]
      exact h_orth v' w'
    · obtain ⟨v', hv'_tail, hv'_ne⟩ :=
        exists_form_zero_and_ne_zero_of_notMem_span HV r vsTail hv0
      have hw0 : ws 0 = 0 := by
        refine HW.nondegenerate (ws 0) fun w' ↦ ?_
        have heval := h_orth v' w'
        rw [Fin.sum_univ_succ, map_add, LinearMap.add_apply, tensorSesqForm_tmul] at heval
        have htail_zero :
            tensorSesqForm HV HW (∑ j : Fin r, vsTail j ⊗ₜ[K] wsTail j) (v' ⊗ₜ[K] w') = 0 := by
          rw [map_sum, LinearMap.sum_apply]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [tensorSesqForm_tmul, hv'_tail j, zero_mul]
        change HV.form (vs 0) v' * HW.form (ws 0) w' +
          tensorSesqForm HV HW (∑ j : Fin r, vsTail j ⊗ₜ[K] wsTail j) (v' ⊗ₜ[K] w') = 0 at heval
        rw [htail_zero, add_zero] at heval
        exact (mul_eq_zero.mp heval).resolve_left hv'_ne
      have hsum_eq :
          (∑ i : Fin (r + 1), vs i ⊗ₜ[K] ws i) = ∑ j : Fin r, vsTail j ⊗ₜ[K] wsTail j := by
        rw [Fin.sum_univ_succ, hw0, TensorProduct.tmul_zero, zero_add]
      rw [hsum_eq]
      refine sum_tmul_eq_zero_of_tensorSesqForm_eq_zero HV HW r vsTail wsTail ?_
      intro v' w'
      rw [← hsum_eq]
      exact h_orth v' w'

/-- Left nondegeneracy of `tensorSesqForm` on $V \otimes_K W$ tested against pure tensors
(`\label{thm:us-ss-tensor-hermitian}`). -/
theorem tensorSesqForm_nondegenerate_of_tmul
    (HV : HermitianSpace K σ V) (HW : HermitianSpace K σ W) (x : V ⊗[K] W)
    (hx : ∀ (v' : V) (w' : W), tensorSesqForm HV HW x (v' ⊗ₜ[K] w') = 0) :
    x = 0 := by
  have hex : ∀ z : V ⊗[K] W, ∃ (r : ℕ) (vs : Fin r → V) (ws : Fin r → W),
      z = ∑ i : Fin r, vs i ⊗ₜ[K] ws i := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul v w =>
      exact ⟨1, fun _ ↦ v, fun _ ↦ w, by simp⟩
    | add x₁ x₂ ih₁ ih₂ =>
      obtain ⟨r₁, vs₁, ws₁, rfl⟩ := ih₁
      obtain ⟨r₂, vs₂, ws₂, rfl⟩ := ih₂
      refine ⟨r₁ + r₂, Fin.append vs₁ vs₂, Fin.append ws₁ ws₂, ?_⟩
      rw [Fin.sum_univ_add]
      simp [Fin.append_left, Fin.append_right]
  obtain ⟨r, vs, ws, rfl⟩ := hex x
  exact sum_tmul_eq_zero_of_tensorSesqForm_eq_zero HV HW r vs ws hx

/-- Left nondegeneracy of `tensorSesqForm` on $V \otimes_K W$
(`\label{thm:us-ss-tensor-hermitian}`). -/
theorem tensorSesqForm_nondegenerate (HV : HermitianSpace K σ V) (HW : HermitianSpace K σ W)
    (x : V ⊗[K] W) (hx : ∀ y : V ⊗[K] W, tensorSesqForm HV HW x y = 0) :
    x = 0 :=
  tensorSesqForm_nondegenerate_of_tmul HV HW x fun v' w' ↦ hx (v' ⊗ₜ[K] w')

/-- The tensor product `HermitianSpace` structure on $V \otimes_K W$
(`\label{def:us-ss-tensor-sesq}`). -/
def tensorHermitianSpace (HV : HermitianSpace K σ V) (HW : HermitianSpace K σ W) :
    HermitianSpace K σ (V ⊗[K] W) where
  form := tensorSesqForm HV HW
  symm := tensorSesqForm_symm HV HW
  nondegenerate := tensorSesqForm_nondegenerate HV HW

@[scoped simp]
theorem tensorHermitianSpace_form (HV : HermitianSpace K σ V) (HW : HermitianSpace K σ W) :
    (tensorHermitianSpace HV HW).form = tensorSesqForm HV HW := rfl

/-- The $\mathbb{Q}$-bilinear trace-symplectic form
$\omega_\delta(x, y) = \mathrm{Tr}_{K/\mathbb{Q}}(h_{V \otimes W}(x, y) / \delta)$ on
$V \otimes_K W$ (`\label{def:us-ss-dual-pair-symplectic}`). -/
noncomputable def dualPairSymplectic [Module ℚ V]
    (HV : HermitianSpace K σ V) (HW : HermitianSpace K σ W) (δ : K) :
    (V ⊗[K] W) →ₗ[ℚ] (V ⊗[K] W) →ₗ[ℚ] ℚ :=
  (tensorHermitianSpace HV HW).altQForm δ

/-- Explicit trace formula for `dualPairSymplectic` (`\label{def:us-ss-dual-pair-symplectic}`). -/
@[scoped simp] theorem dualPairSymplectic_apply [Module ℚ V]
    (HV : HermitianSpace K σ V) (HW : HermitianSpace K σ W) (δ : K) (x y : V ⊗[K] W) :
    dualPairSymplectic HV HW δ x y = Algebra.trace ℚ K (tensorSesqForm HV HW x y / δ) := rfl

/-- Evaluation of `dualPairSymplectic` on pure tensors. -/
theorem dualPairSymplectic_tmul [Module ℚ V]
    (HV : HermitianSpace K σ V) (HW : HermitianSpace K σ W) (δ : K)
    (v v' : V) (w w' : W) :
    dualPairSymplectic HV HW δ (v ⊗ₜ[K] w) (v' ⊗ₜ[K] w') =
      Algebra.trace ℚ K ((HV.form v v' * HW.form w w') / δ) := rfl

/-- When $\sigma(\delta) = -\delta$, `dualPairSymplectic` is skew-symmetric
(`\label{prop:us-ss-symplectic-props}`). -/
theorem dualPairSymplectic_skew [Module ℚ V]
    (HV : HermitianSpace K σ V) (HW : HermitianSpace K σ W) {δ : K} (hδ : σ δ = -δ)
    (x y : V ⊗[K] W) :
    dualPairSymplectic HV HW δ y x = -dualPairSymplectic HV HW δ x y :=
  (tensorHermitianSpace HV HW).altQForm_skew hδ x y

/-- When $\sigma(\delta) = -\delta$, `dualPairSymplectic` is alternating: $\omega_\delta(x, x) = 0$
(`\label{prop:us-ss-symplectic-props}`). -/
theorem dualPairSymplectic_self_eq_zero [Module ℚ V]
    (HV : HermitianSpace K σ V) (HW : HermitianSpace K σ W) {δ : K} (hδ : σ δ = -δ)
    (x : V ⊗[K] W) :
    dualPairSymplectic HV HW δ x x = 0 :=
  (tensorHermitianSpace HV HW).altQForm_self hδ x

/-- Full left nondegeneracy of `dualPairSymplectic` when $[K : \mathbb{Q}] < \infty$ and
$\delta \neq 0$ (`\label{prop:us-ss-symplectic-props}`). -/
theorem dualPairSymplectic_nondegenerate [FiniteDimensional ℚ K] [Module ℚ V]
    (HV : HermitianSpace K σ V) (HW : HermitianSpace K σ W)
    {δ : K} (hδ0 : δ ≠ 0) (x : V ⊗[K] W)
    (hx : ∀ y : V ⊗[K] W, dualPairSymplectic HV HW δ x y = 0) :
    x = 0 := by
  by_contra hx0
  have hex : ∃ y : V ⊗[K] W, tensorSesqForm HV HW x y ≠ 0 := by
    by_contra hnone
    apply hx0
    refine tensorSesqForm_nondegenerate HV HW x fun y ↦ ?_
    by_contra hy
    exact hnone ⟨y, hy⟩
  obtain ⟨y₀, hy₀⟩ := hex
  let z : K := tensorSesqForm HV HW x y₀
  let a : K := σ.symm (δ / z)
  have htr_zero : dualPairSymplectic HV HW δ x (a • y₀) = 0 := hx (a • y₀)
  rw [dualPairSymplectic_apply, tensorSesqForm_smul_right, σ.apply_symm_apply] at htr_zero
  change Algebra.trace ℚ K (((δ / z) * z) / δ) = 0 at htr_zero
  rw [div_mul_cancel₀ _ hy₀, div_self hδ0] at htr_zero
  have htr1 : Algebra.trace ℚ K (1 : K) = (Module.finrank ℚ K : ℚ) := by
    simpa using Algebra.trace_algebraMap (R := ℚ) (S := K) (1 : ℚ)
  rw [htr1] at htr_zero
  exact Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℚ) (M := K)).ne' htr_zero

/-- Pure-tensor nondegeneracy of `dualPairSymplectic` when $[K : \mathbb{Q}] < \infty$ and
$\delta \neq 0$ (`\label{prop:us-ss-symplectic-props}`). -/
theorem dualPairSymplectic_tmul_nondegenerate [FiniteDimensional ℚ K] [Module ℚ V]
    (HV : HermitianSpace K σ V) (HW : HermitianSpace K σ W)
    {δ : K} (hδ0 : δ ≠ 0) (v : V) (w : W)
    (hvw : ∀ (v' : V) (w' : W),
      dualPairSymplectic HV HW δ (v ⊗ₜ[K] w) (v' ⊗ₜ[K] w') = 0) :
    v ⊗ₜ[K] w = 0 := by
  refine dualPairSymplectic_nondegenerate HV HW hδ0 (v ⊗ₜ[K] w) fun y ↦ ?_
  induction y using TensorProduct.inductionOn with
  | tmul v' w' => exact hvw v' w'
  | add y₁ y₂ ih₁ ih₂ => rw [map_add, ih₁, ih₂, add_zero]

end TensorHermitianAndSymplectic

/-! ### 2. Mutually Commuting Reductive Dual Pair $(U(V), U(W)) \subset \mathrm{Sp}(\mathbb{W})$ -/

section ReductiveDualPair

/-- Predicate stating that a $\mathbb{Q}$-linear automorphism $T : E \simeq_{\mathbb{Q}} E$
preserves a $\mathbb{Q}$-bilinear form $\omega$ (`\label{def:us-ss-reductive-dual-pair}`). -/
def PreservesSymplecticForm {E : Type*} [AddCommGroup E] [Module ℚ E]
    (ω : E →ₗ[ℚ] E →ₗ[ℚ] ℚ) (T : E ≃ₗ[ℚ] E) : Prop :=
  ∀ x y : E, ω (T x) (T y) = ω x y

/-- The identity automorphism preserves any $\mathbb{Q}$-bilinear form. -/
theorem preservesSymplecticForm_refl {E : Type*} [AddCommGroup E] [Module ℚ E]
    (ω : E →ₗ[ℚ] E →ₗ[ℚ] ℚ) : PreservesSymplecticForm ω (LinearEquiv.refl ℚ E) := fun x y ↦ by
  simp

/-- Negation `-id` preserves any $\mathbb{Q}$-bilinear form. -/
theorem preservesSymplecticForm_neg {E : Type*} [AddCommGroup E] [Module ℚ E]
    (ω : E →ₗ[ℚ] E →ₗ[ℚ] ℚ) : PreservesSymplecticForm ω (LinearEquiv.neg ℚ) := fun x y ↦ by
  simp

/-- Composition of form-preserving $\mathbb{Q}$-linear automorphisms preserves $\omega$. -/
theorem PreservesSymplecticForm.trans {E : Type*} [AddCommGroup E] [Module ℚ E]
    {ω : E →ₗ[ℚ] E →ₗ[ℚ] ℚ} {T₁ T₂ : E ≃ₗ[ℚ] E}
    (h₁ : PreservesSymplecticForm ω T₁) (h₂ : PreservesSymplecticForm ω T₂) :
    PreservesSymplecticForm ω (T₁.trans T₂) := fun x y ↦ by
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, h₂, h₁]

/-- The inverse of a form-preserving $\mathbb{Q}$-linear automorphism preserves $\omega$. -/
theorem PreservesSymplecticForm.symm {E : Type*} [AddCommGroup E] [Module ℚ E]
    {ω : E →ₗ[ℚ] E →ₗ[ℚ] ℚ} {T : E ≃ₗ[ℚ] E} (hT : PreservesSymplecticForm ω T) :
    PreservesSymplecticForm ω T.symm := fun x y ↦ by
  have h := hT (T.symm x) (T.symm y)
  rw [T.apply_symm_apply, T.apply_symm_apply] at h
  exact h.symm

section DualActPure

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {W : Type*} [AddCommGroup W] [Module K W]

/-- Left dual-pair action $g \mapsto g \otimes \mathrm{id}_W$ of $\mathrm{GL}_K(V)$ on
$V \otimes_K W$ (`\label{def:us-ss-reductive-dual-pair}`). -/
def leftDualAct (g : V ≃ₗ[K] V) : (V ⊗[K] W) ≃ₗ[K] (V ⊗[K] W) :=
  TensorProduct.congr g (LinearEquiv.refl K W)

/-- Right dual-pair action $h \mapsto \mathrm{id}_V \otimes h$ of $\mathrm{GL}_K(W)$ on
$V \otimes_K W$ (`\label{def:us-ss-reductive-dual-pair}`). -/
def rightDualAct (h : W ≃ₗ[K] W) : (V ⊗[K] W) ≃ₗ[K] (V ⊗[K] W) :=
  TensorProduct.congr (LinearEquiv.refl K V) h

@[scoped simp] theorem leftDualAct_tmul (g : V ≃ₗ[K] V) (v : V) (w : W) :
    leftDualAct (W := W) g (v ⊗ₜ[K] w) = g v ⊗ₜ[K] w := rfl

@[scoped simp] theorem rightDualAct_tmul (h : W ≃ₗ[K] W) (v : V) (w : W) :
    rightDualAct (V := V) h (v ⊗ₜ[K] w) = v ⊗ₜ[K] h w := rfl

@[scoped simp] theorem leftDualAct_refl :
    leftDualAct (W := W) (LinearEquiv.refl K V) = LinearEquiv.refl K (V ⊗[K] W) :=
  LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun _ _ ↦ rfl)

@[scoped simp] theorem rightDualAct_refl :
    rightDualAct (V := V) (LinearEquiv.refl K W) = LinearEquiv.refl K (V ⊗[K] W) :=
  LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun _ _ ↦ rfl)

/-- Functoriality of `leftDualAct` under composition (`\label{thm:us-ss-dual-pair-comm}`). -/
theorem leftDualAct_trans (g₁ g₂ : V ≃ₗ[K] V) :
    leftDualAct (W := W) (g₁.trans g₂) =
      (leftDualAct (W := W) g₁).trans (leftDualAct (W := W) g₂) :=
  LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun _ _ ↦ rfl)

/-- Functoriality of `rightDualAct` under composition (`\label{thm:us-ss-dual-pair-comm}`). -/
theorem rightDualAct_trans (h₁ h₂ : W ≃ₗ[K] W) :
    rightDualAct (V := V) (h₁.trans h₂) =
      (rightDualAct (V := V) h₁).trans (rightDualAct (V := V) h₂) :=
  LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun _ _ ↦ rfl)

/-- Exact elementwise commutativity of the left and right dual-pair actions on $V \otimes_K W$
(`\label{thm:us-ss-dual-pair-comm}`). -/
theorem leftDualAct_comm_rightDualAct (g : V ≃ₗ[K] V) (h : W ≃ₗ[K] W) :
    (leftDualAct (W := W) g).trans (rightDualAct (V := V) h) =
      (rightDualAct (V := V) h).trans (leftDualAct (W := W) g) :=
  LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun _ _ ↦ rfl)

end DualActPure

section DualActSymplectic

variable {K : Type*} [Field K] [Algebra ℚ K] {σ : K ≃ₐ[ℚ] K}
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {W : Type*} [AddCommGroup W] [Module K W]

/-- Any $g \in \mathrm{U}(V)$ preserves `tensorSesqForm` under `leftDualAct`. -/
theorem tensorSesqForm_leftDualAct (HV : HermitianSpace K σ V) (HW : HermitianSpace K σ W)
    {g : V ≃ₗ[K] V} (hg : ∀ v₁ v₂ : V, HV.form (g v₁) (g v₂) = HV.form v₁ v₂)
    (x y : V ⊗[K] W) :
    tensorSesqForm HV HW (leftDualAct g x) (leftDualAct g y) = tensorSesqForm HV HW x y := by
  induction x using TensorProduct.inductionOn with
  | tmul v w =>
    induction y using TensorProduct.inductionOn with
    | tmul v' w' =>
      rw [leftDualAct_tmul, leftDualAct_tmul, tensorSesqForm_tmul, tensorSesqForm_tmul, hg v v']
    | add y₁ y₂ ih₁ ih₂ =>
      rw [map_add, map_add, map_add, ih₁, ih₂]
  | add x₁ x₂ ih₁ ih₂ =>
    rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, ih₁, ih₂]

/-- Any $h \in \mathrm{U}(W)$ preserves `tensorSesqForm` under `rightDualAct`. -/
theorem tensorSesqForm_rightDualAct (HV : HermitianSpace K σ V) (HW : HermitianSpace K σ W)
    {h : W ≃ₗ[K] W} (hh : ∀ w₁ w₂ : W, HW.form (h w₁) (h w₂) = HW.form w₁ w₂)
    (x y : V ⊗[K] W) :
    tensorSesqForm HV HW (rightDualAct h x) (rightDualAct h y) = tensorSesqForm HV HW x y := by
  induction x using TensorProduct.inductionOn with
  | tmul v w =>
    induction y using TensorProduct.inductionOn with
    | tmul v' w' =>
      rw [rightDualAct_tmul, rightDualAct_tmul, tensorSesqForm_tmul, tensorSesqForm_tmul, hh w w']
    | add y₁ y₂ ih₁ ih₂ =>
      rw [map_add, map_add, map_add, ih₁, ih₂]
  | add x₁ x₂ ih₁ ih₂ =>
    rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, ih₁, ih₂]

/-- Unitary transformations on $V$ embed into $\mathrm{Sp}(\mathbb{W})$ via `leftDualAct`
(`\label{thm:us-ss-dual-pair-comm}`). -/
theorem preservesSymplecticForm_leftDualAct [Module ℚ V]
    (HV : HermitianSpace K σ V) (HW : HermitianSpace K σ W) (δ : K)
    {g : V ≃ₗ[K] V} (hg : ∀ v₁ v₂ : V, HV.form (g v₁) (g v₂) = HV.form v₁ v₂) :
    PreservesSymplecticForm (dualPairSymplectic HV HW δ)
      ((leftDualAct (W := W) g).restrictScalars ℚ) := fun x y ↦ by
  change Algebra.trace ℚ K (tensorSesqForm HV HW (leftDualAct g x) (leftDualAct g y) / δ) =
    Algebra.trace ℚ K (tensorSesqForm HV HW x y / δ)
  rw [tensorSesqForm_leftDualAct HV HW hg]

/-- Unitary transformations on $W$ embed into $\mathrm{Sp}(\mathbb{W})$ via `rightDualAct`
(`\label{thm:us-ss-dual-pair-comm}`). -/
theorem preservesSymplecticForm_rightDualAct [Module ℚ V]
    (HV : HermitianSpace K σ V) (HW : HermitianSpace K σ W) (δ : K)
    {h : W ≃ₗ[K] W} (hh : ∀ w₁ w₂ : W, HW.form (h w₁) (h w₂) = HW.form w₁ w₂) :
    PreservesSymplecticForm (dualPairSymplectic HV HW δ)
      ((rightDualAct (V := V) h).restrictScalars ℚ) := fun x y ↦ by
  change Algebra.trace ℚ K (tensorSesqForm HV HW (rightDualAct h x) (rightDualAct h y) / δ) =
    Algebra.trace ℚ K (tensorSesqForm HV HW x y / δ)
  rw [tensorSesqForm_rightDualAct HV HW hh]

end DualActSymplectic

end ReductiveDualPair

/-! ### 3. The Unitary Doubling Seesaw Diagram and Lagrangian Polarizations -/

section DiagSubspace

/-- The diagonal $R$-submodule $\Delta_M = \{(m, m) \mid m \in M\} \le M \times M$
(`\label{prop:us-ss-lagrangian-polarization}`). -/
def diagSubspace (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] :
    Submodule R (M × M) where
  carrier := {p : M × M | p.1 = p.2}
  zero_mem' := rfl
  add_mem' hp hq := congrArg₂ (· + ·) hp hq
  smul_mem' c _ hp := congrArg (c • ·) hp

@[scoped simp]
theorem mem_diagSubspace_iff {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {p : M × M} : p ∈ diagSubspace R M ↔ p.1 = p.2 := Iff.rfl

/-- The doubled $\mathbb{Q}$-bilinear form $\omega^{\square}((x_1, x_2), (y_1, y_2)) =
\omega(x_1, y_1) - \omega(x_2, y_2)$ on $E \times E$ (`\label{def:us-ss-doubled-seesaw}`). -/
def doubledSymplectic {E : Type*} [AddCommGroup E] [Module ℚ E]
    (ω : E →ₗ[ℚ] E →ₗ[ℚ] ℚ) : (E × E) →ₗ[ℚ] (E × E) →ₗ[ℚ] ℚ where
  toFun (x : E × E) :=
    ({ toFun := fun (y : E × E) ↦ ω x.1 y.1 - ω x.2 y.2
       map_add' := fun (y₁ : E × E) (y₂ : E × E) ↦ by
         change ω x.1 (y₁.1 + y₂.1) - ω x.2 (y₁.2 + y₂.2) =
           (ω x.1 y₁.1 - ω x.2 y₁.2) + (ω x.1 y₂.1 - ω x.2 y₂.2)
         rw [map_add, map_add]
         abel
       map_smul' := fun q (y : E × E) ↦ by
         change ω x.1 (q • y.1) - ω x.2 (q • y.2) = q * (ω x.1 y.1 - ω x.2 y.2)
         rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_sub] } : (E × E) →ₗ[ℚ] ℚ)
  map_add' (x₁ : E × E) (x₂ : E × E) :=
    LinearMap.ext fun (y : E × E) ↦ by
      change ω (x₁.1 + x₂.1) y.1 - ω (x₁.2 + x₂.2) y.2 =
        (ω x₁.1 y.1 - ω x₁.2 y.2) + (ω x₂.1 y.1 - ω x₂.2 y.2)
      rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply]
      abel
  map_smul' q (x : E × E) :=
    LinearMap.ext fun (y : E × E) ↦ by
      change ω (q • x.1) y.1 - ω (q • x.2) y.2 = q * (ω x.1 y.1 - ω x.2 y.2)
      rw [map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul, smul_eq_mul, mul_sub]

@[scoped simp] theorem doubledSymplectic_apply {E : Type*} [AddCommGroup E] [Module ℚ E]
    (ω : E →ₗ[ℚ] E →ₗ[ℚ] ℚ) (x y : E × E) :
    doubledSymplectic ω x y = ω x.1 y.1 - ω x.2 y.2 := rfl

end DiagSubspace

section SeesawLinear

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {W : Type*} [AddCommGroup W] [Module K W]

/-- Left seesaw splitting
$((V \times V) \otimes_K W) \simeq_K (V \otimes_K W) \times (V \otimes_K W)$
(`\label{def:us-ss-doubled-seesaw}`). -/
def seesawSplitLeft : ((V × V) ⊗[K] W) ≃ₗ[K] (V ⊗[K] W) × (V ⊗[K] W) :=
  TensorProduct.prodLeft K K V V W

/-- Right seesaw splitting
$(V \otimes_K (W \times W)) \simeq_K (V \otimes_K W) \times (V \otimes_K W)$
(`\label{def:us-ss-doubled-seesaw}`). -/
def seesawSplitRight : (V ⊗[K] (W × W)) ≃ₗ[K] (V ⊗[K] W) × (V ⊗[K] W) :=
  TensorProduct.prodRight K K V W W

/-- Seesaw switch equivalence
$\Psi : ((V \times V) \otimes_K W) \simeq_K (V \otimes_K (W \times W))$
(`\label{def:us-ss-doubled-seesaw}`). -/
def seesawSwitch : ((V × V) ⊗[K] W) ≃ₗ[K] (V ⊗[K] (W × W)) :=
  seesawSplitLeft.trans seesawSplitRight.symm

@[scoped simp] theorem seesawSplitLeft_tmul (v₁ v₂ : V) (w : W) :
    seesawSplitLeft ((v₁, v₂) ⊗ₜ[K] w) = (v₁ ⊗ₜ[K] w, v₂ ⊗ₜ[K] w) := rfl

@[scoped simp] theorem seesawSplitRight_tmul (v : V) (w₁ w₂ : W) :
    seesawSplitRight (v ⊗ₜ[K] (w₁, w₂)) = (v ⊗ₜ[K] w₁, v ⊗ₜ[K] w₂) := rfl

@[scoped simp] theorem seesawSplitRight_seesawSwitch (x : (V × V) ⊗[K] W) :
    seesawSplitRight (seesawSwitch x) = seesawSplitLeft x :=
  seesawSplitRight.apply_symm_apply (seesawSplitLeft x)

/-- Action of `seesawSwitch` on a pure tensor $(v_1, v_2) \otimes w$. -/
theorem seesawSwitch_tmul (v₁ v₂ : V) (w : W) :
    seesawSwitch ((v₁, v₂) ⊗ₜ[K] w) = v₁ ⊗ₜ[K] (w, (0 : W)) + v₂ ⊗ₜ[K] ((0 : W), w) := by
  apply seesawSplitRight.injective
  rw [seesawSplitRight_seesawSwitch, seesawSplitLeft_tmul, map_add,
    seesawSplitRight_tmul, seesawSplitRight_tmul]
  simp

/-- On diagonal vectors, `seesawSwitch ((v, v) ⊗ₜ w) = v ⊗ₜ (w, w)`. -/
@[scoped simp]
theorem seesawSwitch_diag_tmul (v : V) (w : W) :
    seesawSwitch ((v, v) ⊗ₜ[K] w) = v ⊗ₜ[K] (w, w) := by
  apply seesawSplitRight.injective
  rw [seesawSplitRight_seesawSwitch, seesawSplitLeft_tmul, seesawSplitRight_tmul]

/-- Product-diagonal action intertwining across `seesawSplitLeft`:
$((g_1 \times g_2) \otimes h)$ corresponds to $(g_1 \otimes h) \times (g_2 \otimes h)$. -/
theorem seesawSplitLeft_intertwines (g₁ g₂ : V ≃ₗ[K] V) (h : W ≃ₗ[K] W)
    (x : (V × V) ⊗[K] W) :
    seesawSplitLeft (((leftDualAct (g₁.prodCongr g₂)).trans (rightDualAct h)) x) =
      (((leftDualAct g₁).trans (rightDualAct h)).prodCongr
        ((leftDualAct g₂).trans (rightDualAct h))) (seesawSplitLeft x) := by
  induction x using TensorProduct.inductionOn with
  | tmul p w =>
    rcases p with ⟨v₁, v₂⟩
    rfl
  | add x₁ x₂ ih₁ ih₂ =>
    rw [map_add, map_add, ih₁, ih₂, map_add, map_add]

/-- Dual seesaw action intertwining across `seesawSplitRight`:
$(g \otimes (h_1 \times h_2))$ corresponds to $(g \otimes h_1) \times (g \otimes h_2)$. -/
theorem seesawSplitRight_intertwines (g : V ≃ₗ[K] V) (h₁ h₂ : W ≃ₗ[K] W)
    (z : V ⊗[K] (W × W)) :
    seesawSplitRight (((leftDualAct g).trans (rightDualAct (h₁.prodCongr h₂))) z) =
      (((leftDualAct g).trans (rightDualAct h₁)).prodCongr
        ((leftDualAct g).trans (rightDualAct h₂))) (seesawSplitRight z) := by
  induction z using TensorProduct.inductionOn with
  | tmul v q =>
    rcases q with ⟨w₁, w₂⟩
    rfl
  | add z₁ z₂ ih₁ ih₂ =>
    rw [map_add, map_add, ih₁, ih₂, map_add, map_add]

/-- **Kudla Seesaw Reciprocity of Group Actions** (`\label{thm:us-ss-seesaw-compatibility}`):
1. Under `seesawSwitch` and `seesawSplitRight`, the product action of $(g_1, g_2)$ and diagonal $h$
   on $(V \times V) \otimes_K W$ equals $(g_1 \otimes h, g_2 \otimes h)$ on
   $(V \otimes_K W) \times (V \otimes_K W)$.
2. Under `seesawSplitRight`, the dual seesaw action of $g$ and $(h_1, h_2)$ on
   $V \otimes_K (W \times W)$ equals $(g \otimes h_1, g \otimes h_2)$ on
   $(V \otimes_K W) \times (V \otimes_K W)$.
3. On the diagonal $g_1 = g_2 = g$ and $h_1 = h_2 = h$, `seesawSwitch` intertwines
   $((g \times g) \otimes h)$ directly with $(g \otimes (h \times h))$. -/
theorem seesaw_intertwining_identity (g g₁ g₂ : V ≃ₗ[K] V) (h h₁ h₂ : W ≃ₗ[K] W) :
    (∀ x : (V × V) ⊗[K] W,
      seesawSplitRight
        (seesawSwitch (((leftDualAct (g₁.prodCongr g₂)).trans (rightDualAct h)) x)) =
      (((leftDualAct g₁).trans (rightDualAct h)).prodCongr
        ((leftDualAct g₂).trans (rightDualAct h))) (seesawSplitLeft x)) ∧
    (∀ z : V ⊗[K] (W × W),
      seesawSplitRight (((leftDualAct g).trans (rightDualAct (h₁.prodCongr h₂))) z) =
      (((leftDualAct g).trans (rightDualAct h₁)).prodCongr
        ((leftDualAct g).trans (rightDualAct h₂))) (seesawSplitRight z)) ∧
    (∀ x : (V × V) ⊗[K] W,
      seesawSwitch (((leftDualAct (g.prodCongr g)).trans (rightDualAct h)) x) =
      ((leftDualAct g).trans (rightDualAct (h.prodCongr h))) (seesawSwitch x)) := by
  refine ⟨fun x ↦ ?_, seesawSplitRight_intertwines g h₁ h₂, fun x ↦ ?_⟩
  · rw [seesawSplitRight_seesawSwitch]
    exact seesawSplitLeft_intertwines g₁ g₂ h x
  · apply seesawSplitRight.injective
    rw [seesawSplitRight_seesawSwitch, seesawSplitLeft_intertwines g g h x,
      seesawSplitRight_intertwines g h h (seesawSwitch x), seesawSplitRight_seesawSwitch]

variable (K V W) in
/-- Left diagonal polarization $\mathcal{L}_V = \mathrm{im}(\Delta_V \otimes_K W \to
(V \times V) \otimes_K W)$ (`\label{prop:us-ss-lagrangian-polarization}`). -/
def leftDiagPolarization : Submodule K ((V × V) ⊗[K] W) :=
  LinearMap.range ((diagSubspace K V).subtype.rTensor W)

variable (K V W) in
/-- Right diagonal polarization $\mathcal{L}_W = \mathrm{im}(V \otimes_K \Delta_W \to
V \otimes_K (W \times W))$ (`\label{prop:us-ss-lagrangian-polarization}`). -/
def rightDiagPolarization : Submodule K (V ⊗[K] (W × W)) :=
  LinearMap.range ((diagSubspace K W).subtype.lTensor V)

/-- Under `seesawSplitLeft`, `leftDiagPolarization` maps onto `diagSubspace K (V ⊗[K] W)`. -/
theorem seesawSplitLeft_maps_diagPolarization :
    Submodule.map (seesawSplitLeft (K := K) (V := V) (W := W)).toLinearMap
      (leftDiagPolarization K V W) = diagSubspace K (V ⊗[K] W) := by
  apply le_antisymm
  · rintro _ ⟨x, ⟨u, rfl⟩, rfl⟩
    rw [mem_diagSubspace_iff]
    induction u using TensorProduct.inductionOn with
    | tmul d w =>
      rcases d with ⟨⟨v₁, v₂⟩, hd⟩
      have hv : v₁ = v₂ := hd
      subst hv
      rfl
    | add u₁ u₂ ih₁ ih₂ =>
      rw [map_add, map_add, Prod.fst_add, Prod.snd_add, ih₁, ih₂]
  · intro q hq
    rcases q with ⟨z₁, z₂⟩
    have hz : z₁ = z₂ := hq
    subst hz
    clear hq
    induction z₁ using TensorProduct.inductionOn with
    | tmul v w =>
      exact ⟨(v, v) ⊗ₜ[K] w, ⟨⟨(v, v), rfl⟩ ⊗ₜ[K] w, rfl⟩, rfl⟩
    | add a b iha ihb =>
      have hpair : (a + b, a + b) = (a, a) + (b, b) := rfl
      rw [hpair]
      exact Submodule.add_mem _ iha ihb

/-- Under `seesawSplitRight`, `rightDiagPolarization` maps onto `diagSubspace K (V ⊗[K] W)`. -/
theorem seesawSplitRight_maps_diagPolarization :
    Submodule.map (seesawSplitRight (K := K) (V := V) (W := W)).toLinearMap
      (rightDiagPolarization K V W) = diagSubspace K (V ⊗[K] W) := by
  apply le_antisymm
  · rintro _ ⟨z, ⟨u, rfl⟩, rfl⟩
    rw [mem_diagSubspace_iff]
    induction u using TensorProduct.inductionOn with
    | tmul v d =>
      rcases d with ⟨⟨w₁, w₂⟩, hd⟩
      have hw : w₁ = w₂ := hd
      subst hw
      rfl
    | add u₁ u₂ ih₁ ih₂ =>
      rw [map_add, map_add, Prod.fst_add, Prod.snd_add, ih₁, ih₂]
  · intro q hq
    rcases q with ⟨z₁, z₂⟩
    have hz : z₁ = z₂ := hq
    subst hz
    clear hq
    induction z₁ using TensorProduct.inductionOn with
    | tmul v w =>
      exact ⟨v ⊗ₜ[K] (w, w), ⟨v ⊗ₜ[K] ⟨(w, w), rfl⟩, rfl⟩, rfl⟩
    | add a b iha ihb =>
      have hpair : (a + b, a + b) = (a, a) + (b, b) := rfl
      rw [hpair]
      exact Submodule.add_mem _ iha ihb

/-- **Lagrangian Polarization Transport**: `seesawSwitch` maps $\Delta_V \otimes_K W$ onto
$V \otimes_K \Delta_W$ (`\label{prop:us-ss-lagrangian-polarization}`). -/
theorem seesawSwitch_maps_diagPolarization :
    Submodule.map (seesawSwitch (K := K) (V := V) (W := W)).toLinearMap
      (leftDiagPolarization K V W) = rightDiagPolarization K V W := by
  apply Submodule.map_injective_of_injective seesawSplitRight.injective
  rw [← Submodule.map_comp]
  have hcomp :
      (seesawSplitRight (K := K) (V := V) (W := W)).toLinearMap.comp
        (seesawSwitch (K := K) (V := V) (W := W)).toLinearMap =
      (seesawSplitLeft (K := K) (V := V) (W := W)).toLinearMap :=
    LinearMap.ext seesawSplitRight_seesawSwitch
  rw [hcomp, seesawSplitLeft_maps_diagPolarization, seesawSplitRight_maps_diagPolarization]

end SeesawLinear

section DoublingSeesaw

variable {K : Type*} [Field K] [Algebra ℚ K] {σ : K ≃ₐ[ℚ] K}
variable {V : Type*} [AddCommGroup V] [Module K V]
variable {W : Type*} [AddCommGroup W] [Module K W]

/-- The split doubled Hermitian space $V^{\square} = V \times V$ equipped with
$h_{V^{\square}}((v_1, v_2), (v_1', v_2')) = h_V(v_1, v_1') - h_V(v_2, v_2')$
(`\label{def:us-ss-doubled-seesaw}`). -/
def doubledHermitianSpace (H : HermitianSpace K σ V) : HermitianSpace K σ (V × V) where
  form :=
    { toFun := fun x ↦
        { toFun := fun y ↦ H.form x.1 y.1 - H.form x.2 y.2
          map_add' := fun y₁ y₂ ↦ by
            change H.form x.1 (y₁.1 + y₂.1) - H.form x.2 (y₁.2 + y₂.2) =
              (H.form x.1 y₁.1 - H.form x.2 y₁.2) + (H.form x.1 y₂.1 - H.form x.2 y₂.2)
            rw [map_add, map_add]
            abel
          map_smul' := fun a y ↦ by
            change H.form x.1 (a • y.1) - H.form x.2 (a • y.2) =
              σ a * (H.form x.1 y.1 - H.form x.2 y.2)
            rw [H.form_smul_right, H.form_smul_right, mul_sub] }
      map_add' := fun x₁ x₂ ↦ by
        refine LinearMap.ext fun y ↦ ?_
        change H.form (x₁.1 + x₂.1) y.1 - H.form (x₁.2 + x₂.2) y.2 =
          (H.form x₁.1 y.1 - H.form x₁.2 y.2) + (H.form x₂.1 y.1 - H.form x₂.2 y.2)
        rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply]
        abel
      map_smul' := fun a x ↦ by
        refine LinearMap.ext fun y ↦ ?_
        change H.form (a • x.1) y.1 - H.form (a • x.2) y.2 =
          a * (H.form x.1 y.1 - H.form x.2 y.2)
        rw [H.form_smul_left, H.form_smul_left, mul_sub] }
  symm := fun x y ↦ by
    change H.form y.1 x.1 - H.form y.2 x.2 = σ (H.form x.1 y.1 - H.form x.2 y.2)
    rw [map_sub, H.symm x.1 y.1, H.symm x.2 y.2]
  nondegenerate := fun x hx ↦ by
    have hx1 : x.1 = 0 := by
      refine H.nondegenerate x.1 fun y₁ ↦ ?_
      have h := hx (y₁, 0)
      change H.form x.1 y₁ - H.form x.2 0 = 0 at h
      rw [H.form_zero_right, sub_zero] at h
      exact h
    have hx2 : x.2 = 0 := by
      refine H.nondegenerate x.2 fun y₂ ↦ ?_
      have h := hx (0, y₂)
      change H.form x.1 0 - H.form x.2 y₂ = 0 at h
      rw [H.form_zero_right, zero_sub, neg_eq_zero] at h
      exact h
    exact Prod.ext hx1 hx2

@[scoped simp]
theorem doubledHermitianSpace_form (H : HermitianSpace K σ V) (x y : V × V) :
    (doubledHermitianSpace H).form x y = H.form x.1 y.1 - H.form x.2 y.2 :=
  rfl

/-- Left seesaw splitting preserves the tensor sesquilinear form. -/
theorem seesawSplitLeft_sesqForm (HV : HermitianSpace K σ V) (HW : HermitianSpace K σ W)
    (x y : (V × V) ⊗[K] W) :
    tensorSesqForm HV HW (seesawSplitLeft x).1 (seesawSplitLeft y).1 -
      tensorSesqForm HV HW (seesawSplitLeft x).2 (seesawSplitLeft y).2 =
      tensorSesqForm (doubledHermitianSpace HV) HW x y := by
  induction x using TensorProduct.inductionOn with
  | tmul p w =>
    rcases p with ⟨v₁, v₂⟩
    induction y using TensorProduct.inductionOn with
    | tmul p' w' =>
      rcases p' with ⟨v₁', v₂'⟩
      rw [seesawSplitLeft_tmul, seesawSplitLeft_tmul, tensorSesqForm_tmul, tensorSesqForm_tmul,
        tensorSesqForm_tmul, doubledHermitianSpace_form, sub_mul]
    | add y₁ y₂ ih₁ ih₂ =>
      rw [map_add, Prod.fst_add, Prod.snd_add, map_add, map_add, map_add, ← ih₁, ← ih₂]
      abel
  | add x₁ x₂ ih₁ ih₂ =>
    rw [map_add, Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, map_add,
      LinearMap.add_apply, map_add, LinearMap.add_apply, ← ih₁, ← ih₂]
    abel

/-- Right seesaw splitting preserves the tensor sesquilinear form. -/
theorem seesawSplitRight_sesqForm (HV : HermitianSpace K σ V) (HW : HermitianSpace K σ W)
    (z z' : V ⊗[K] (W × W)) :
    tensorSesqForm HV HW (seesawSplitRight z).1 (seesawSplitRight z').1 -
      tensorSesqForm HV HW (seesawSplitRight z).2 (seesawSplitRight z').2 =
      tensorSesqForm HV (doubledHermitianSpace HW) z z' := by
  induction z using TensorProduct.inductionOn with
  | tmul v q =>
    rcases q with ⟨w₁, w₂⟩
    induction z' using TensorProduct.inductionOn with
    | tmul v' q' =>
      rcases q' with ⟨w₁', w₂'⟩
      rw [seesawSplitRight_tmul, seesawSplitRight_tmul, tensorSesqForm_tmul, tensorSesqForm_tmul,
        tensorSesqForm_tmul, doubledHermitianSpace_form, mul_sub]
    | add z₁' z₂' ih₁ ih₂ =>
      rw [map_add, Prod.fst_add, Prod.snd_add, map_add, map_add, map_add, ← ih₁, ← ih₂]
      abel
  | add z₁ z₂ ih₁ ih₂ =>
    rw [map_add, Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, map_add,
      LinearMap.add_apply, map_add, LinearMap.add_apply, ← ih₁, ← ih₂]
    abel

/-- `seesawSwitch` is a Hermitian isometry between $(V^{\square}) \otimes_K W$ and
$V \otimes_K (W^{\square})$. -/
theorem seesawSwitch_sesqForm (HV : HermitianSpace K σ V) (HW : HermitianSpace K σ W)
    (x y : (V × V) ⊗[K] W) :
    tensorSesqForm HV (doubledHermitianSpace HW) (seesawSwitch x) (seesawSwitch y) =
      tensorSesqForm (doubledHermitianSpace HV) HW x y := by
  rw [← seesawSplitRight_sesqForm HV HW (seesawSwitch x) (seesawSwitch y),
    seesawSplitRight_seesawSwitch, seesawSplitRight_seesawSwitch,
    seesawSplitLeft_sesqForm HV HW x y]

/-- `seesawSplitLeft` is a $\mathbb{Q}$-symplectic isometry
(`\label{thm:us-ss-seesaw-compatibility}`). -/
theorem seesawSplitLeft_preserves_symplectic [Module ℚ V]
    (HV : HermitianSpace K σ V) (HW : HermitianSpace K σ W) (δ : K)
    (x y : (V × V) ⊗[K] W) :
    doubledSymplectic (dualPairSymplectic HV HW δ) (seesawSplitLeft x) (seesawSplitLeft y) =
      dualPairSymplectic (doubledHermitianSpace HV) HW δ x y := by
  rw [doubledSymplectic_apply, dualPairSymplectic_apply, dualPairSymplectic_apply,
    dualPairSymplectic_apply, ← map_sub, ← sub_div, seesawSplitLeft_sesqForm]

/-- `seesawSplitRight` is a $\mathbb{Q}$-symplectic isometry
(`\label{thm:us-ss-seesaw-compatibility}`). -/
theorem seesawSplitRight_preserves_symplectic [Module ℚ V]
    (HV : HermitianSpace K σ V) (HW : HermitianSpace K σ W) (δ : K)
    (z z' : V ⊗[K] (W × W)) :
    doubledSymplectic (dualPairSymplectic HV HW δ) (seesawSplitRight z) (seesawSplitRight z') =
      dualPairSymplectic HV (doubledHermitianSpace HW) δ z z' := by
  rw [doubledSymplectic_apply, dualPairSymplectic_apply, dualPairSymplectic_apply,
    dualPairSymplectic_apply, ← map_sub, ← sub_div, seesawSplitRight_sesqForm]

/-- **Seesaw Symplectic Compatibility**: `seesawSwitch` is an exact $\mathbb{Q}$-symplectic
isometry (`\label{thm:us-ss-seesaw-compatibility}`). -/
theorem seesawSwitch_preserves_symplectic [Module ℚ V]
    (HV : HermitianSpace K σ V) (HW : HermitianSpace K σ W) (δ : K)
    (x y : (V × V) ⊗[K] W) :
    dualPairSymplectic HV (doubledHermitianSpace HW) δ (seesawSwitch x) (seesawSwitch y) =
      dualPairSymplectic (doubledHermitianSpace HV) HW δ x y := by
  rw [← seesawSplitRight_preserves_symplectic HV HW δ (seesawSwitch x) (seesawSwitch y),
    seesawSplitRight_seesawSwitch, seesawSplitRight_seesawSwitch,
    seesawSplitLeft_preserves_symplectic HV HW δ x y]

/-- **Maximal Total Isotropy (Lagrangian Property)**: when $[K : \mathbb{Q}] < \infty$ and
$\delta \neq 0$, `leftDiagPolarization` equals its own symplectic orthogonal complement
(`\label{prop:us-ss-lagrangian-polarization}`). -/
theorem mem_leftDiagPolarization_iff_symplectic_ortho [FiniteDimensional ℚ K] [Module ℚ V]
    (HV : HermitianSpace K σ V) (HW : HermitianSpace K σ W) {δ : K} (hδ0 : δ ≠ 0)
    (x : (V × V) ⊗[K] W) :
    x ∈ leftDiagPolarization K V W ↔
      ∀ y ∈ leftDiagPolarization K V W,
        dualPairSymplectic (doubledHermitianSpace HV) HW δ x y = 0 := by
  have hmem_iff : x ∈ leftDiagPolarization K V W ↔
      seesawSplitLeft x ∈ diagSubspace K (V ⊗[K] W) := by
    rw [← seesawSplitLeft_maps_diagPolarization]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨x', hx', heq⟩ ↦ seesawSplitLeft.injective heq ▸ hx'⟩
  rw [hmem_iff, mem_diagSubspace_iff]
  constructor
  · intro hdiag y hy
    have hy_diag : (seesawSplitLeft y).1 = (seesawSplitLeft y).2 := by
      have hmap : seesawSplitLeft y ∈ diagSubspace K (V ⊗[K] W) := by
        rw [← seesawSplitLeft_maps_diagPolarization]
        exact ⟨y, hy, rfl⟩
      exact hmap
    rw [← seesawSplitLeft_preserves_symplectic HV HW δ x y, doubledSymplectic_apply,
      hdiag, hy_diag, sub_self]
  · intro horth
    have hdiff_zero : (seesawSplitLeft x).1 - (seesawSplitLeft x).2 = 0 := by
      refine dualPairSymplectic_nondegenerate HV HW hδ0 _ fun u ↦ ?_
      have hu_mem : seesawSplitLeft.symm (u, u) ∈ leftDiagPolarization K V W := by
        have hmap : (u, u) ∈
            Submodule.map (seesawSplitLeft (K := K) (V := V) (W := W)).toLinearMap
              (leftDiagPolarization K V W) := by
          rw [seesawSplitLeft_maps_diagPolarization, mem_diagSubspace_iff]
        obtain ⟨y, hy, hy_eq⟩ := hmap
        have hy_eq' : seesawSplitLeft y = (u, u) := hy_eq
        have hy_symm : seesawSplitLeft.symm (u, u) = y :=
          seesawSplitLeft.injective ((seesawSplitLeft.apply_symm_apply (u, u)).trans hy_eq'.symm)
        rwa [hy_symm]
      have h0 := horth (seesawSplitLeft.symm (u, u)) hu_mem
      rw [← seesawSplitLeft_preserves_symplectic HV HW δ, seesawSplitLeft.apply_symm_apply,
        doubledSymplectic_apply] at h0
      rw [map_sub, LinearMap.sub_apply]
      exact h0
    exact sub_eq_zero.mp hdiff_zero

end DoublingSeesaw

/-! ### 4. Concrete Witness over $\mathbb{Q}(\sqrt{-3})$ and Sharpness of Skew-Conjugacy -/

section QuadNeg3Witness

/-- Unit rank-one Hermitian space $h_W(u, v) = u \overline{v}$ over $\mathbb{Q}(\sqrt{-3})$
(`\label{ex:us-ss-quadneg3-witness}`). -/
noncomputable def unitRankOneSpace :
    HermitianSpace UnitaryShimura.QuadNeg3 UnitaryShimura.conjNeg3
      (Fin 1 → UnitaryShimura.QuadNeg3) :=
  UnitaryShimura.diagHermitianSpace UnitaryShimura.conjNeg3
    (UnitaryShimura.involutive_of_ne_one UnitaryShimura.conjNeg3_ne_one) ![1]

@[scoped simp]
theorem unitRankOneSpace_form (u v : Fin 1 → UnitaryShimura.QuadNeg3) :
    unitRankOneSpace.form u v = u 0 * UnitaryShimura.conjNeg3 (v 0) := by
  rw [unitRankOneSpace, UnitaryShimura.diagHermitianSpace_form, Fintype.sum_unique]
  simp

private lemma quadNeg3_omega_skew_and_ne_zero :
    let δ : UnitaryShimura.QuadNeg3 := QuadraticAlgebra.omega
    UnitaryShimura.conjNeg3 δ = -δ ∧ δ ≠ 0 ∧
      Algebra.trace ℚ UnitaryShimura.QuadNeg3 (1 : UnitaryShimura.QuadNeg3) = 2 := by
  intro δ
  let θ := NumberField.integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := -3))
  have hθ : (θ : UnitaryShimura.QuadNeg3) = δ := NumberField.algebraMap_integralSqrt _
  have hconj : UnitaryShimura.conjNeg3 δ = -δ := by
    rw [← hθ]
    exact NumberField.quadraticConj_gen (QuadraticAlgebra.minpoly_integralSqrt_omega (d := -3))
      (QuadraticAlgebra.adjoin_integralSqrt_omega (d := -3))
  have hsq : δ ^ 2 = algebraMap ℚ UnitaryShimura.QuadNeg3 ((-3 : ℤ) : ℚ) := by
    rw [← hθ]
    exact NumberField.coe_gen_sq_ratCast (QuadraticAlgebra.minpoly_integralSqrt_omega (d := -3))
  have hne : δ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hsq
    have hrat : (0 : ℚ) = ((-3 : ℤ) : ℚ) :=
      (algebraMap ℚ UnitaryShimura.QuadNeg3).injective ((map_zero _).trans hsq)
    norm_num at hrat
  have htr1 : Algebra.trace ℚ UnitaryShimura.QuadNeg3 (1 : UnitaryShimura.QuadNeg3) = 2 := by
    have h1 := Algebra.trace_algebraMap (R := ℚ) (S := UnitaryShimura.QuadNeg3) (1 : ℚ)
    rw [map_one, Algebra.IsQuadraticExtension.finrank_eq_two ℚ UnitaryShimura.QuadNeg3,
      nsmul_eq_mul] at h1
    rw [h1]
    norm_num
  exact ⟨hconj, hne, htr1⟩

private lemma sig11Space_e0_self :
    let e₀ : Fin 2 → UnitaryShimura.QuadNeg3 := ![1, 0]
    UnitaryShimura.sig11Space.form e₀ e₀ = 1 := by
  intro e₀
  rw [UnitaryShimura.sig11Space_def, UnitaryShimura.diagHermitianSpace_form, Fin.sum_univ_two]
  simp [e₀]

/-- Concrete unitary reflection $(x_0, x_1) \mapsto (x_0, -x_1)$ on `sig11Space` embeds as an
unconditional symplectic automorphism of `dualPairSymplectic`. -/
theorem preservesSymplecticForm_quadNeg3_reflection :
    let reflV : (Fin 2 → UnitaryShimura.QuadNeg3) ≃ₗ[UnitaryShimura.QuadNeg3]
        (Fin 2 → UnitaryShimura.QuadNeg3) :=
      LinearEquiv.piCongrRight fun i : Fin 2 ↦
        if i = 0 then LinearEquiv.refl _ _ else LinearEquiv.neg _
    PreservesSymplecticForm
      (dualPairSymplectic UnitaryShimura.sig11Space unitRankOneSpace QuadraticAlgebra.omega)
      ((leftDualAct (W := Fin 1 → UnitaryShimura.QuadNeg3) reflV).restrictScalars ℚ) := by
  intro reflV
  refine preservesSymplecticForm_leftDualAct UnitaryShimura.sig11Space unitRankOneSpace
    QuadraticAlgebra.omega fun v₁ v₂ ↦ ?_
  rw [UnitaryShimura.sig11Space_def, UnitaryShimura.diagHermitianSpace_form,
    UnitaryShimura.diagHermitianSpace_form, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [reflV]

/-- Second concrete symplectic automorphism: central negation $-I$ on the tensor product space
`(Fin 2 → QuadNeg3) ⊗[QuadNeg3] (Fin 1 → QuadNeg3)` preserves `dualPairSymplectic`. -/
theorem preservesSymplecticForm_quadNeg3_neg :
    PreservesSymplecticForm
      (dualPairSymplectic UnitaryShimura.sig11Space unitRankOneSpace QuadraticAlgebra.omega)
      (LinearEquiv.neg ℚ) :=
  preservesSymplecticForm_neg _

/-- **Concrete $\mathbb{Q}(\sqrt{-3})$ Dual-Pair Witness** (`\label{ex:us-ss-quadneg3-witness}`):
for $\delta = \sqrt{-3}$ on `sig11Space ⊗ unitRankOneSpace`, `dualPairSymplectic` is skew-conjugate,
alternating, nondegenerate, and evaluates to $2 \neq 0$ on $((\sqrt{-3} e_0) \otimes f_0,
e_0 \otimes f_0)$. -/
theorem quadNeg3_dualPair_witness :
    let δ : UnitaryShimura.QuadNeg3 := QuadraticAlgebra.omega
    let e₀ : Fin 2 → UnitaryShimura.QuadNeg3 := ![1, 0]
    let f₀ : Fin 1 → UnitaryShimura.QuadNeg3 := ![1]
    UnitaryShimura.conjNeg3 δ = -δ ∧ δ ≠ 0 ∧
    (∀ x, dualPairSymplectic UnitaryShimura.sig11Space unitRankOneSpace δ x x = 0) ∧
    (∀ x, (∀ y, dualPairSymplectic UnitaryShimura.sig11Space unitRankOneSpace δ x y = 0) →
      x = 0) ∧
    dualPairSymplectic UnitaryShimura.sig11Space unitRankOneSpace δ
      ((δ • e₀) ⊗ₜ[UnitaryShimura.QuadNeg3] f₀) (e₀ ⊗ₜ[UnitaryShimura.QuadNeg3] f₀) = 2 := by
  intro δ e₀ f₀
  obtain ⟨hconj, hne, htr1⟩ := quadNeg3_omega_skew_and_ne_zero
  refine ⟨hconj, hne,
    dualPairSymplectic_self_eq_zero UnitaryShimura.sig11Space unitRankOneSpace hconj,
    dualPairSymplectic_nondegenerate UnitaryShimura.sig11Space unitRankOneSpace hne, ?_⟩
  rw [dualPairSymplectic_tmul, UnitaryShimura.sig11Space.form_smul_left, sig11Space_e0_self,
    unitRankOneSpace_form]
  have hf0 : f₀ 0 * UnitaryShimura.conjNeg3 (f₀ 0) = 1 := by simp [f₀]
  rw [hf0, mul_one, mul_one, div_self hne, htr1]

/-- **Sharpness of Skew-Conjugacy** (`\label{ex:us-ss-quadneg3-witness}`): when $\delta = 1$
($\sigma(1) = 1 \neq -1$), `dualPairSymplectic` evaluates to $2 \neq 0$ on the diagonal pair
$(e_0 \otimes f_0, e_0 \otimes f_0)$ and therefore fails to be alternating. -/
theorem not_alternating_dualPairSymplectic_of_fixed_delta :
    let e₀ : Fin 2 → UnitaryShimura.QuadNeg3 := ![1, 0]
    let f₀ : Fin 1 → UnitaryShimura.QuadNeg3 := ![1]
    UnitaryShimura.conjNeg3 (1 : UnitaryShimura.QuadNeg3) ≠ -(1 : UnitaryShimura.QuadNeg3) ∧
    dualPairSymplectic UnitaryShimura.sig11Space unitRankOneSpace 1
      (e₀ ⊗ₜ[UnitaryShimura.QuadNeg3] f₀) (e₀ ⊗ₜ[UnitaryShimura.QuadNeg3] f₀) = 2 ∧
    ¬ ∀ x, dualPairSymplectic UnitaryShimura.sig11Space unitRankOneSpace 1 x x = 0 := by
  intro e₀ f₀
  obtain ⟨_, _, htr1⟩ := quadNeg3_omega_skew_and_ne_zero
  have hfixed :
      UnitaryShimura.conjNeg3 (1 : UnitaryShimura.QuadNeg3) ≠ -(1 : UnitaryShimura.QuadNeg3) := by
    rw [map_one]
    intro h1
    have hrat : (1 : ℚ) = -1 := (algebraMap ℚ UnitaryShimura.QuadNeg3).injective (by simpa using h1)
    norm_num at hrat
  have heval :
      dualPairSymplectic UnitaryShimura.sig11Space unitRankOneSpace 1
        (e₀ ⊗ₜ[UnitaryShimura.QuadNeg3] f₀) (e₀ ⊗ₜ[UnitaryShimura.QuadNeg3] f₀) = 2 := by
    rw [dualPairSymplectic_tmul, sig11Space_e0_self, unitRankOneSpace_form]
    have hf0 : f₀ 0 * UnitaryShimura.conjNeg3 (f₀ 0) = 1 := by simp [f₀]
    rw [hf0, mul_one, div_one, htr1]
  refine ⟨hfixed, heval, fun hall ↦ ?_⟩
  have h0 := hall (e₀ ⊗ₜ[UnitaryShimura.QuadNeg3] f₀)
  rw [heval] at h0
  norm_num at h0

end QuadNeg3Witness

end UnitaryShimura.SeesawPetersson.SymplecticSeesaw
