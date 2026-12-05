/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Field.TransferInstance
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep.WeilDeligneFactor
public import PaperLib.NumberTheory.ModularityLifting.FilteredPhiModule.WeakAdmissibility

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Higher-Weight Semistable Steinberg Hyodo–Kato Realization and Local–Global Compatibility

Constructs the two-dimensional semistable Steinberg filtered $(\varphi, N)$-module
$D_{\mathrm{st}}(V_{f, \mathfrak{p}}^*)$ for $f \in S_k^{\mathrm{new}}(\Gamma_1(N))$
($k \ge 2$, in particular $k \ge 3$) at $p \parallel N$ with $p \nmid \mathrm{cond}(\chi_f)$,
establishing weak admissibility, Mazur–Teitelbaum $\mathcal{L}$-invariant rigidity, non-splitness,
higher-weight irreducibility, sharpness obstructions, Saito–Carayol compatibility
$\mathrm{WD}(D_{\mathrm{st}}) \cong \mathrm{Sp}_2(\alpha)$, and closed $0$-binder ground
witnesses at $p = 3, 5$ and $k = 3, 4$, under standard Lean axioms.

## References

* T. Saito, *Modular forms and $p$-adic Hodge theory*, Invent. Math. **129** (1997), 607–620.
* H. Carayol, *Sur les représentations $\ell$-adiques associées aux formes modulaires de Hilbert*,
  Ann. Sci. École Norm. Sup. (4) **19** (1986), 409–468.
* O. Hyodo and K. Kato, *Semi-stable reduction and crystalline cohomology with logarithmic poles*,
  Astérisque **223** (1994), 221–268; K. Kato, Astérisque **295** (2004), 117–290, MR2104361.
* B. Mazur, Contemp. Math. **165** (1994), 1–20; J. Teitelbaum, Invent. Math. **101** (1990),
  395–410.
-/

public noncomputable section

open Polynomial
open scoped TensorProduct
open PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep

namespace PaperLib.NumberTheory.EulerSystems.Kato.BadPrimeCurves

private lemma fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨_ | _ | _, _⟩ <;> [exact Or.inl rfl; exact Or.inr rfl; omega]

/-! ### 1. Steinberg $(\varphi, N)$-Module Basis, Frobenius, Monodromy, and Non-Splitness -/

section SteinbergOperators
variable (K₀ : Type*) [Field K₀]

/-- First standard basis vector $e_0 = (1, 0) \in K_0^2$, spanning $\ker N = \mathrm{im}\,N$. -/
@[expose] def steinbergE0 : Fin 2 → K₀ := Pi.single 0 1
/-- Second standard basis vector $e_1 = (0, 1) \in K_0^2$, satisfying $N(e_1) = e_0$. -/
@[expose] def steinbergE1 : Fin 2 → K₀ := Pi.single 1 1
/-- Coordinate evaluation of `steinbergE0` at `0`. -/
@[simp] theorem steinbergE0_zero : steinbergE0 K₀ 0 = 1 := rfl
/-- Coordinate evaluation of `steinbergE0` at `1`. -/
@[simp] theorem steinbergE0_one : steinbergE0 K₀ 1 = 0 := rfl
/-- Coordinate evaluation of `steinbergE1` at `0`. -/
@[simp] theorem steinbergE1_zero : steinbergE1 K₀ 0 = 0 := rfl
/-- Coordinate evaluation of `steinbergE1` at `1`. -/
@[simp] theorem steinbergE1_one : steinbergE1 K₀ 1 = 1 := rfl
/-- Any vector `v : Fin 2 → K₀` expands as `v 0 • e_0 + v 1 • e_1`. -/
theorem eq_smul_steinbergE0_add_smul_steinbergE1 (v : Fin 2 → K₀) :
    v = v 0 • steinbergE0 K₀ + v 1 • steinbergE1 K₀ := by
  ext i; rcases fin2_eq i with rfl | rfl <;> simp
/-- Logarithmic monodromy operator $N : K_0^2 \to K_0^2$ ($e_0 \mapsto 0$, $e_1 \mapsto e_0$). -/
@[expose] def steinbergMonodromy : Module.End K₀ (Fin 2 → K₀) where
  toFun v := ![v 1, 0]
  map_add' u v := by ext i; rcases fin2_eq i with rfl | rfl <;> simp
  map_smul' c v := by ext i; rcases fin2_eq i with rfl | rfl <;> simp

variable {K₀}

/-- Monodromy annihilates $e_0$: $N(e_0) = 0$. -/
@[simp] theorem steinbergMonodromy_e0 : steinbergMonodromy K₀ (steinbergE0 K₀) = 0 := by
  ext i; rcases fin2_eq i with rfl | rfl <;> simp [steinbergMonodromy]
/-- Monodromy maps $e_1$ to $e_0$: $N(e_1) = e_0$. -/
@[simp] theorem steinbergMonodromy_e1 :
    steinbergMonodromy K₀ (steinbergE1 K₀) = steinbergE0 K₀ := by
  ext i; rcases fin2_eq i with rfl | rfl <;> simp [steinbergMonodromy]
/-- Two-step nilpotency of Steinberg monodromy: $N^2 = 0$. -/
theorem steinbergMonodromy_sq : steinbergMonodromy K₀ ^ 2 = 0 :=
  LinearMap.ext fun _ ↦ funext fun i ↦ by
    rcases fin2_eq i with rfl | rfl <;> simp [sq, Module.End.mul_eq_comp, steinbergMonodromy]
/-- Steinberg monodromy is strictly nonzero: $N \ne 0$. -/
theorem steinbergMonodromy_ne_zero : steinbergMonodromy K₀ ≠ 0 := fun h0 ↦ by
  have he : steinbergMonodromy K₀ (steinbergE1 K₀) = 0 := by rw [h0]; rfl
  rw [steinbergMonodromy_e1] at he; exact one_ne_zero (congr_fun he 0)
/-- The kernel of `steinbergMonodromy K₀` is the line $K_0 \cdot e_0$. -/
theorem ker_steinbergMonodromy_eq_span :
    LinearMap.ker (steinbergMonodromy K₀) = Submodule.span K₀ {steinbergE0 K₀} := by
  ext v; simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
  refine ⟨fun hv ↦ ⟨v 0, ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · have hv1 : v 1 = 0 := congr_fun hv 0
    ext i; rcases fin2_eq i with rfl | rfl <;> simp [hv1]
  · rw [← hc, map_smul, steinbergMonodromy_e0, smul_zero]
/-- On $K_0^2$, the image of Steinberg monodromy equals its kernel: $\mathrm{im}\,N = \ker N$. -/
theorem range_steinbergMonodromy_eq_ker :
    LinearMap.range (steinbergMonodromy K₀) = LinearMap.ker (steinbergMonodromy K₀) := by
  ext v; rw [LinearMap.mem_range, ker_steinbergMonodromy_eq_span, Submodule.mem_span_singleton]
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨u 1, by rw [← hu]; ext i; rcases fin2_eq i with rfl | rfl <;>
    simp [steinbergMonodromy]⟩, fun ⟨c, hc⟩ ↦ ⟨c • steinbergE1 K₀, by
    rw [map_smul, steinbergMonodromy_e1, hc]⟩⟩
/-- The monodromy kernel $\ker N$ has $K_0$-dimension $1$. -/
theorem finrank_ker_steinbergMonodromy :
    Module.finrank K₀ (LinearMap.ker (steinbergMonodromy K₀)) = 1 := by
  rw [ker_steinbergMonodromy_eq_span]
  exact finrank_span_singleton fun h0 ↦ one_ne_zero (congr_fun h0 0)
/-- **Classification of monodromy-stable subspaces**: every $N$-stable $K_0$-subspace of $K_0^2$
is $\bot$, $\ker N = K_0 \cdot e_0$, or $\top$. -/
theorem eq_bot_or_ker_or_top_of_monodromy_stable {D' : Submodule K₀ (Fin 2 → K₀)}
    (hN : ∀ v ∈ D', steinbergMonodromy K₀ v ∈ D') :
    D' = ⊥ ∨ D' = LinearMap.ker (steinbergMonodromy K₀) ∨ D' = ⊤ := by
  by_cases hsub : D' ≤ LinearMap.ker (steinbergMonodromy K₀)
  · by_cases hbot : D' = ⊥
    · exact Or.inl hbot
    · right; left
      obtain ⟨v, hvD, hv0⟩ : ∃ v ∈ D', v ≠ 0 := by
        by_contra hall; push Not at hall
        exact hbot (le_antisymm (fun x hx ↦ by simp [hall x hx]) bot_le)
      have hvspan : v ∈ Submodule.span K₀ {steinbergE0 K₀} :=
        ker_steinbergMonodromy_eq_span (K₀ := K₀) ▸ hsub hvD
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hvspan
      have hc0 : c ≠ 0 := fun hc ↦ hv0 (by simp [hc])
      refine le_antisymm hsub (by
        rw [ker_steinbergMonodromy_eq_span, Submodule.span_singleton_le_iff_mem]
        simpa [smul_smul, inv_mul_cancel₀ hc0] using D'.smul_mem c⁻¹ hvD)
  · right; right
    obtain ⟨w, hwD, hwnot⟩ : ∃ w ∈ D', w ∉ LinearMap.ker (steinbergMonodromy K₀) := by
      by_contra hall; push Not at hall; exact hsub hall
    have hw1 : w 1 ≠ 0 := fun h1 ↦ hwnot <| by
      rw [LinearMap.mem_ker]; ext i; rcases fin2_eq i with rfl | rfl <;>
        simp [steinbergMonodromy, h1]
    have hNw : steinbergMonodromy K₀ w = w 1 • steinbergE0 K₀ := by
      ext i; rcases fin2_eq i with rfl | rfl <;> simp [steinbergMonodromy]
    have he0 : steinbergE0 K₀ ∈ D' := by
      simpa [hNw, smul_smul, inv_mul_cancel₀ hw1] using D'.smul_mem (w 1)⁻¹ (hN w hwD)
    have he1 : steinbergE1 K₀ ∈ D' := by
      have hdeq : w - w 0 • steinbergE0 K₀ = w 1 • steinbergE1 K₀ := by
        ext i; rcases fin2_eq i with rfl | rfl <;> simp
      simpa [hdeq, smul_smul, inv_mul_cancel₀ hw1] using
        D'.smul_mem (w 1)⁻¹ (D'.sub_mem hwD (D'.smul_mem (w 0) he0))
    exact eq_top_iff.mpr fun v _ ↦ (eq_smul_steinbergE0_add_smul_steinbergE1 K₀ v).symm ▸
      D'.add_mem (D'.smul_mem (v 0) he0) (D'.smul_mem (v 1) he1)
/-- **Non-splitness of the Steinberg monodromy extension**: $\ker N$ admits no $N$-stable
complement in $K_0^2$. -/
theorem not_exists_monodromy_stable_compl :
    ¬ ∃ W : Submodule K₀ (Fin 2 → K₀),
        IsCompl (LinearMap.ker (steinbergMonodromy K₀)) W ∧
          ∀ v ∈ W, steinbergMonodromy K₀ v ∈ W := by
  rintro ⟨W, hcompl, hN⟩
  have he0 : steinbergE0 K₀ ∈ LinearMap.ker (steinbergMonodromy K₀) := by
    rw [LinearMap.mem_ker, steinbergMonodromy_e0]
  rcases eq_bot_or_ker_or_top_of_monodromy_stable hN with rfl | rfl | rfl
  · have htop : LinearMap.ker (steinbergMonodromy K₀) = ⊤ := by simpa using hcompl.sup_eq_top
    have he1 : steinbergE1 K₀ ∈ LinearMap.ker (steinbergMonodromy K₀) :=
      htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, steinbergMonodromy_e1] at he1; exact one_ne_zero (congr_fun he1 0)
  · have hbot : LinearMap.ker (steinbergMonodromy K₀) = ⊥ := by simpa using hcompl.inf_eq_bot
    rw [hbot, Submodule.mem_bot] at he0; exact one_ne_zero (congr_fun he0 0)
  · have hbot : LinearMap.ker (steinbergMonodromy K₀) = ⊥ := by simpa using hcompl.inf_eq_bot
    rw [hbot, Submodule.mem_bot] at he0; exact one_ne_zero (congr_fun he0 0)
/-- Diagonal crystalline Frobenius $\varphi : K_0^2 \simeq_{K_0} K_0^2$
($\varphi(e_0) = \alpha e_0$, $\varphi(e_1) = p\alpha e_1$). -/
@[expose] def steinbergFrob (p : ℕ) (hp0 : (p : K₀) ≠ 0) (α : K₀ˣ) :
    (Fin 2 → K₀) ≃ₗ[K₀] (Fin 2 → K₀) where
  toFun v := ![(α : K₀) * v 0, ((p : K₀) * (α : K₀)) * v 1]
  invFun v :=
    ![((α⁻¹ : K₀ˣ) : K₀) * v 0, (p : K₀)⁻¹ * ((α⁻¹ : K₀ˣ) : K₀) * v 1]
  left_inv v := by
    ext i; rcases fin2_eq i with rfl | rfl <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Units.val_inv_eq_inv_val] <;> field_simp [hp0, α.ne_zero]
  right_inv v := by
    ext i; rcases fin2_eq i with rfl | rfl <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Units.val_inv_eq_inv_val] <;> field_simp [hp0, α.ne_zero]
  map_add' u v := by
    ext i; rcases fin2_eq i with rfl | rfl <;>
      simp only [Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] <;> ring
  map_smul' c v := by
    ext i; rcases fin2_eq i with rfl | rfl <;>
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> ring
/-- Action of Steinberg Frobenius on $e_0$: $\varphi(e_0) = \alpha e_0$. -/
@[simp] theorem steinbergFrob_e0 (p : ℕ) (hp0 : (p : K₀) ≠ 0) (α : K₀ˣ) :
    steinbergFrob p hp0 α (steinbergE0 K₀) = (α : K₀) • steinbergE0 K₀ := by
  ext i; rcases fin2_eq i with rfl | rfl <;> simp [steinbergFrob]
/-- Action of Steinberg Frobenius on $e_1$: $\varphi(e_1) = (p \alpha) e_1$. -/
@[simp] theorem steinbergFrob_e1 (p : ℕ) (hp0 : (p : K₀) ≠ 0) (α : K₀ˣ) :
    steinbergFrob p hp0 α (steinbergE1 K₀) =
      ((p : K₀) * (α : K₀)) • steinbergE1 K₀ := by
  ext i; rcases fin2_eq i with rfl | rfl <;> simp [steinbergFrob]
/-- **Hyodo–Kato Frobenius–monodromy commutation**: $N \circ \varphi = p(\varphi \circ N)$. -/
theorem steinbergMonodromy_comp_frob (p : ℕ) (hp0 : (p : K₀) ≠ 0) (α : K₀ˣ) :
    steinbergMonodromy K₀ ∘ₗ (steinbergFrob p hp0 α).toLinearMap =
      (p : K₀) • ((steinbergFrob p hp0 α).toLinearMap ∘ₗ steinbergMonodromy K₀) :=
  LinearMap.ext fun v ↦ funext fun i ↦ by
    rcases fin2_eq i with rfl | rfl
    · change ((p : K₀) * (α : K₀)) * v 1 = (p : K₀) * ((α : K₀) * v 1); ring
    · change (0 : K₀) = (p : K₀) * (((p : K₀) * (α : K₀)) * 0); ring
/-- Matrix of `steinbergFrob p hp0 α` in `Pi.basisFun K₀ (Fin 2)`. -/
theorem toMatrix_steinbergFrob (p : ℕ) (hp0 : (p : K₀) ≠ 0) (α : K₀ˣ) :
    LinearMap.toMatrix (Pi.basisFun K₀ (Fin 2)) (Pi.basisFun K₀ (Fin 2))
      (steinbergFrob p hp0 α).toLinearMap =
      Matrix.diagonal ![(α : K₀), (p : K₀) * (α : K₀)] := by
  ext i j; rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
  rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
    simp [steinbergFrob, Matrix.diagonal]
/-- Determinant of Steinberg Frobenius: $\det(\varphi) = p \alpha^2$. -/
theorem det_steinbergFrob (p : ℕ) (hp0 : (p : K₀) ≠ 0) (α : K₀ˣ) :
    LinearMap.det (steinbergFrob p hp0 α).toLinearMap = (p : K₀) * (α : K₀) ^ 2 := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun K₀ (Fin 2)), toMatrix_steinbergFrob,
    Matrix.det_diagonal, Fin.prod_univ_two]; simp; ring
/-- Trace of Steinberg Frobenius: $\mathrm{tr}(\varphi) = \alpha (p + 1)$. -/
theorem trace_steinbergFrob (p : ℕ) (hp0 : (p : K₀) ≠ 0) (α : K₀ˣ) :
    LinearMap.trace K₀ (Fin 2 → K₀) (steinbergFrob p hp0 α).toLinearMap =
      (α : K₀) * ((p : K₀) + 1) := by
  rw [LinearMap.trace_eq_matrix_trace K₀ (Pi.basisFun K₀ (Fin 2)), toMatrix_steinbergFrob,
    Matrix.trace_diagonal, Fin.sum_univ_two]; simp; ring

end SteinbergOperators

/-! ### 2. Mazur–Teitelbaum Hodge Filtration, $\mathcal{L}$-Rigidity, and `steinbergHKModule` -/

section HodgeFiltrationAndModule
variable (K₀ : Type*) [Field K₀] (K : Type*) [Field K] [Algebra K₀ K]

/-- First base-changed basis vector $1 \otimes e_0 \in K \otimes_{K_0} K_0^2$. -/
@[expose] def steinbergTensorE0 : K ⊗[K₀] (Fin 2 → K₀) :=
  (1 : K) ⊗ₜ[K₀] steinbergE0 K₀
/-- Second base-changed basis vector $1 \otimes e_1 \in K \otimes_{K_0} K_0^2$. -/
@[expose] def steinbergTensorE1 : K ⊗[K₀] (Fin 2 → K₀) :=
  (1 : K) ⊗ₜ[K₀] steinbergE1 K₀
/-- Mazur–Teitelbaum generator $v_{\mathcal{L}} = 1 \otimes e_1 - \mathcal{L}(1 \otimes e_0)$. -/
@[expose] def hodgeLineVec (L : K) : K ⊗[K₀] (Fin 2 → K₀) :=
  steinbergTensorE1 K₀ K - L • steinbergTensorE0 K₀ K
/-- Mazur–Teitelbaum Hodge line $\mathrm{Fil}^{k - 1} = \mathrm{span}_K\{v_{\mathcal{L}}\}$. -/
@[expose] def hodgeLine (L : K) : Submodule K (K ⊗[K₀] (Fin 2 → K₀)) :=
  Submodule.span K {hodgeLineVec K₀ K L}
/-- Weight-$k$ decreasing Hodge filtration on $K \otimes_{K_0} K_0^2$ with jumps at $0, k - 1$. -/
@[expose] def steinbergHodgeFil (k : ℕ) (L : K) :
    ℤ → Submodule K (K ⊗[K₀] (Fin 2 → K₀)) :=
  fun i ↦ if i ≤ 0 then ⊤ else if i ≤ (k : ℤ) - 1 then hodgeLine K₀ K L else ⊥
/-- Base-changed standard basis $(1 \otimes e_0, 1 \otimes e_1)$ of $K \otimes_{K_0} K_0^2$. -/
def steinbergTensorBasis : Module.Basis (Fin 2) K (K ⊗[K₀] (Fin 2 → K₀)) :=
  (Pi.basisFun K₀ (Fin 2)).baseChange K
/-- Evaluating `steinbergTensorBasis` at `0` gives `steinbergTensorE0`. -/
@[simp] theorem steinbergTensorBasis_zero :
    steinbergTensorBasis K₀ K 0 = steinbergTensorE0 K₀ K := by
  simp [steinbergTensorBasis, steinbergTensorE0, steinbergE0]
/-- Evaluating `steinbergTensorBasis` at `1` gives `steinbergTensorE1`. -/
@[simp] theorem steinbergTensorBasis_one :
    steinbergTensorBasis K₀ K 1 = steinbergTensorE1 K₀ K := by
  simp [steinbergTensorBasis, steinbergTensorE1, steinbergE1]

private lemma repr_hodgeLineVec (L : K) :
    (steinbergTensorBasis K₀ K).repr (hodgeLineVec K₀ K L) 0 = -L ∧
      (steinbergTensorBasis K₀ K).repr (hodgeLineVec K₀ K L) 1 = 1 := by
  rw [hodgeLineVec, ← steinbergTensorBasis_zero K₀ K, ← steinbergTensorBasis_one K₀ K]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
    Module.Basis.repr_self, Finsupp.single_apply, Fin.zero_ne_one, h10, ↓reduceIte,
    mul_one, mul_zero, zero_sub, sub_zero, and_self]

private def hodgeShearEquiv (L : K) : (Fin 2 → K) ≃ₗ[K] (Fin 2 → K) where
  toFun v := ![v 0 - L * v 1, v 1]
  invFun v := ![v 0 + L * v 1, v 1]
  left_inv v := by ext i; rcases fin2_eq i with rfl | rfl <;> simp
  right_inv v := by ext i; rcases fin2_eq i with rfl | rfl <;> simp
  map_add' u v := by
    ext i; rcases fin2_eq i with rfl | rfl
    · simp only [Pi.add_apply, Matrix.cons_val_zero]; ring
    · rfl
  map_smul' c v := by
    ext i; rcases fin2_eq i with rfl | rfl
    · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Matrix.cons_val_zero]; ring
    · rfl
/-- Adapted $K$-basis $(1 \otimes e_0, v_{\mathcal{L}})$ for `steinbergHodgeFil`. -/
def steinbergAdaptedBasis (L : K) : Module.Basis (Fin 2) K (K ⊗[K₀] (Fin 2 → K₀)) :=
  (steinbergTensorBasis K₀ K).map ((steinbergTensorBasis K₀ K).equivFun.trans
    ((hodgeShearEquiv K L).trans (steinbergTensorBasis K₀ K).equivFun.symm))
/-- First adapted basis vector is $1 \otimes e_0$. -/
@[simp] theorem steinbergAdaptedBasis_zero (L : K) :
    steinbergAdaptedBasis K₀ K L 0 = steinbergTensorE0 K₀ K := by
  apply (steinbergTensorBasis K₀ K).equivFun.injective
  rw [steinbergAdaptedBasis, Module.Basis.map_apply, ← steinbergTensorBasis_zero K₀ K]
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  ext i; rcases fin2_eq i with rfl | rfl <;>
    simp [-steinbergTensorBasis_zero, -steinbergTensorBasis_one, hodgeShearEquiv,
      Module.Basis.equivFun_apply]
/-- Second adapted basis vector is $v_{\mathcal{L}} = 1 \otimes e_1 - \mathcal{L}(1 \otimes e_0)$.
-/
@[simp] theorem steinbergAdaptedBasis_one (L : K) :
    steinbergAdaptedBasis K₀ K L 1 = hodgeLineVec K₀ K L := by
  apply (steinbergTensorBasis K₀ K).equivFun.injective
  rw [steinbergAdaptedBasis, Module.Basis.map_apply, hodgeLineVec,
    ← steinbergTensorBasis_zero K₀ K, ← steinbergTensorBasis_one K₀ K]
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, map_sub, map_smul]
  ext i; rcases fin2_eq i with rfl | rfl <;>
    simp [-steinbergTensorBasis_zero, -steinbergTensorBasis_one, hodgeShearEquiv,
      Module.Basis.equivFun_apply]
/-- $(1 \otimes e_0, v_{\mathcal{L}})$ with weights $(0, k - 1)$ is adapted to
`steinbergHodgeFil` for $k \ge 2$. -/
theorem isAdaptedZBasis_steinbergHodgeFil {k : ℕ} (hk : 2 ≤ k) (L : K) :
    Submodule.IsAdaptedZBasis (steinbergHodgeFil K₀ K k L)
      (steinbergAdaptedBasis K₀ K L) ![0, (k : ℤ) - 1] := by
  intro i; simp only [steinbergHodgeFil]; split_ifs with h0 hk1
  · rw [show {s : Fin 2 | i ≤ (![0, (k : ℤ) - 1] : Fin 2 → ℤ) s} = Set.univ by
      ext s; rcases fin2_eq s with rfl | rfl <;> simp <;> omega,
      Set.image_univ, (steinbergAdaptedBasis K₀ K L).span_eq]
  · rw [show {s : Fin 2 | i ≤ (![0, (k : ℤ) - 1] : Fin 2 → ℤ) s} = {1} by
      ext s; rcases fin2_eq s with rfl | rfl <;> simp <;> omega,
      Set.image_singleton, steinbergAdaptedBasis_one, hodgeLine]
  · rw [show {s : Fin 2 | i ≤ (![0, (k : ℤ) - 1] : Fin 2 → ℤ) s} = ∅ by
      ext s; rcases fin2_eq s with rfl | rfl <;> simp <;> omega,
      Set.image_empty, Submodule.span_empty]
/-- Exhaustive separated decreasing property for `steinbergHodgeFil` ($k \ge 2$). -/
theorem isExhaustiveSeparatedDecreasing_steinbergHodgeFil {k : ℕ} (hk : 2 ≤ k) (L : K) :
    Submodule.IsExhaustiveSeparatedDecreasing (steinbergHodgeFil K₀ K k L) :=
  (isAdaptedZBasis_steinbergHodgeFil K₀ K hk L).isExhaustiveSeparatedDecreasing
/-- Exact Hodge endpoint of `steinbergHodgeFil`: $t_H = k - 1$. -/
theorem hodgeEndpoint_steinbergHodgeFil {k : ℕ} (hk : 2 ≤ k) (L : K) :
    Submodule.hodgeEndpoint (steinbergHodgeFil K₀ K k L) = (k : ℤ) - 1 := by
  rw [(isAdaptedZBasis_steinbergHodgeFil K₀ K hk L).hodgeEndpoint_eq_sum, Fin.sum_univ_two]; simp
/-- Graded Hodge–Tate dimensions of `steinbergHodgeFil`: $1$ at $0, k - 1$ and $0$ elsewhere. -/
theorem zGradedDim_steinbergHodgeFil {k : ℕ} (hk : 2 ≤ k) (L : K) (i : ℤ) :
    Submodule.zGradedDim (steinbergHodgeFil K₀ K k L) i =
      (if i = 0 then 1 else 0) + (if i = (k : ℤ) - 1 then 1 else 0) := by
  have had := isAdaptedZBasis_steinbergHodgeFil K₀ K hk L
  have _ : FiniteDimensional K (K ⊗[K₀] (Fin 2 → K₀)) :=
    Module.Finite.of_basis (steinbergAdaptedBasis K₀ K L)
  rw [Submodule.zGradedDim_eq_sub (had.isExhaustiveSeparatedDecreasing.antitone
      (Int.le_add_one le_rfl)), had.finrank_eq_card i, had.finrank_eq_card (i + 1)]
  have hcard : ∀ j : ℤ, Nat.card {s : Fin 2 // j ≤ (![0, (k : ℤ) - 1] : Fin 2 → ℤ) s} =
      (if j ≤ 0 then 1 else 0) + (if j ≤ (k : ℤ) - 1 then 1 else 0) := fun j ↦ by
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_two]; rfl
  rw [hcard i, hcard (i + 1)]; split_ifs <;> omega
/-- Transversality: `hodgeLine K₀ K L` is disjoint from $K \cdot (1 \otimes e_0)$. -/
theorem hodgeLine_inf_ker_eq_bot (L : K) :
    hodgeLine K₀ K L ⊓ Submodule.span K {steinbergTensorE0 K₀ K} = ⊥ :=
  eq_bot_iff.mpr fun _ ⟨hxL, hx0⟩ ↦ by
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hxL
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx0
    have h1 := congr_arg (fun z ↦ (steinbergTensorBasis K₀ K).repr z 1) (hb.trans ha.symm)
    rw [map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
      (repr_hodgeLineVec K₀ K L).2, ← steinbergTensorBasis_zero K₀ K, Module.Basis.repr_self,
      Finsupp.single_apply] at h1
    rw [Submodule.mem_bot, ← hb, show b = 0 by simpa using h1, zero_smul]
/-- Injectivity: `hodgeLine K₀ K L₁ = hodgeLine K₀ K L₂ ↔ L₁ = L₂`. -/
theorem hodgeLine_inj {L₁ L₂ : K} :
    hodgeLine K₀ K L₁ = hodgeLine K₀ K L₂ ↔ L₁ = L₂ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hmem : hodgeLineVec K₀ K L₁ ∈ hodgeLine K₀ K L₂ :=
    heq ▸ Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have h0 := congr_arg (fun z ↦ (steinbergTensorBasis K₀ K).repr z 0) hc
  have h1 := congr_arg (fun z ↦ (steinbergTensorBasis K₀ K).repr z 1) hc
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, (repr_hodgeLineVec K₀ K L₂).1,
    (repr_hodgeLineVec K₀ K L₁).1] at h0
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, (repr_hodgeLineVec K₀ K L₂).2,
    (repr_hodgeLineVec K₀ K L₁).2, mul_one] at h1
  rw [h1, one_mul] at h0; exact neg_inj.mp h0.symm
/-- **Unique recovery of $\mathcal{L}$**: every $1$-dimensional $K$-subspace transverse to
$K \cdot (1 \otimes e_0)$ equals `hodgeLine K₀ K L` for a unique $\mathcal{L} \in K$. -/
theorem existsUnique_L_of_isCompl_ker {S : Submodule K (K ⊗[K₀] (Fin 2 → K₀))}
    (hdim : Module.finrank K S = 1)
    (hdisj : S ⊓ Submodule.span K {steinbergTensorE0 K₀ K} = ⊥) :
    ∃! L : K, S = hodgeLine K₀ K L := by
  obtain ⟨v, hvS, hv0⟩ : ∃ v ∈ S, v ≠ 0 := by
    by_contra hall; push Not at hall
    have hbot : S = ⊥ := le_antisymm (fun x hx ↦ by simp [hall x hx]) bot_le
    rw [hbot, finrank_bot] at hdim; exact zero_ne_one hdim
  set b := steinbergTensorBasis K₀ K; set c0 := b.repr v 0; set c1 := b.repr v 1
  have hv_exp : v = c0 • steinbergTensorE0 K₀ K + c1 • steinbergTensorE1 K₀ K := by
    have hs := (b.sum_repr v).symm; rw [Fin.sum_univ_two] at hs
    simpa only [b, c0, c1, steinbergTensorBasis_zero, steinbergTensorBasis_one] using hs
  have hv1 : c1 ≠ 0 := fun h1 ↦ hv0 <| (Submodule.mem_bot K).mp <| hdisj ▸ ⟨hvS, by
    rw [hv_exp, h1, zero_smul, add_zero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))⟩
  let L : K := -c1⁻¹ * c0
  have hv_eq : c1⁻¹ • v = hodgeLineVec K₀ K L := by
    rw [hv_exp, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hv1, one_smul]
    simp only [hodgeLineVec, L, neg_mul, neg_smul, sub_eq_add_neg, neg_neg, add_comm]
  have hle : hodgeLine K₀ K L ≤ S := by
    rw [hodgeLine, Submodule.span_singleton_le_iff_mem, ← hv_eq]; exact S.smul_mem _ hvS
  have hdimL : Module.finrank K (hodgeLine K₀ K L) = 1 :=
    finrank_span_singleton fun h0 ↦ (one_ne_zero : (1 : K) ≠ 0) <| by
      simpa [(repr_hodgeLineVec K₀ K L).2] using
        congr_arg (fun z ↦ (steinbergTensorBasis K₀ K).repr z 1) h0
  have _ : FiniteDimensional K (K ⊗[K₀] (Fin 2 → K₀)) := Module.Finite.of_basis b
  have hS_eq : S = hodgeLine K₀ K L :=
    (Submodule.eq_of_le_of_finrank_eq hle (hdimL.trans hdim.symm)).symm
  exact ⟨L, hS_eq, fun L' hL' ↦ (hodgeLine_inj K₀ K).mp (hL'.symm.trans hS_eq)⟩
end HodgeFiltrationAndModule
section SteinbergHKModule
variable {K₀ : Type*} [Field K₀]
/-- Concrete two-dimensional **Steinberg filtered $(\varphi, N)$-module** on $K_0^2$ ($k \ge 2$)
with Frobenius $\mathrm{diag}(\alpha, p\alpha)$, monodromy $N(e_1) = e_0$, and Hodge line
`hodgeLine K₀ K L` in weight $k - 1$. -/
def steinbergHKModule (p : ℕ) (hp0 : (p : K₀) ≠ 0) (K : Type*) [Field K] [Algebra K₀ K]
    (k : ℕ) (hk : 2 ≤ k) (α : K₀ˣ) (L : K) :
    FilteredPhiNModule p K₀ (RingEquiv.refl K₀) K (Fin 2 → K₀) where
  frobenius := steinbergFrob p hp0 α
  monodromy := steinbergMonodromy K₀
  filtration := steinbergHodgeFil K₀ K k L
  monodromy_nilpotent := ⟨2, steinbergMonodromy_sq⟩
  monodromy_frobenius x := LinearMap.congr_fun (steinbergMonodromy_comp_frob p hp0 α) x
  filtration_exhaustiveSeparatedDecreasing :=
    isExhaustiveSeparatedDecreasing_steinbergHodgeFil K₀ K hk L
variable {K : Type*} [Field K] [Algebra K₀ K]
/-- `steinbergHKModule` has nonzero monodromy (non-crystalline). -/
theorem steinbergHKModule_monodromy_ne_zero (p : ℕ) (hp0 : (p : K₀) ≠ 0)
    (k : ℕ) (hk : 2 ≤ k) (α : K₀ˣ) (L : K) :
    (steinbergHKModule p hp0 K k hk α L).monodromy ≠ 0 := steinbergMonodromy_ne_zero
/-- The top Hodge step $\mathrm{Fil}^{k - 1}$ of `steinbergHKModule` is `hodgeLine K₀ K L`. -/
theorem steinbergHKModule_fil_top_weight (p : ℕ) (hp0 : (p : K₀) ≠ 0)
    (k : ℕ) (hk : 2 ≤ k) (α : K₀ˣ) (L : K) :
    (steinbergHKModule p hp0 K k hk α L).filtration ((k : ℤ) - 1) = hodgeLine K₀ K L := by
  change steinbergHodgeFil K₀ K k L ((k : ℤ) - 1) = hodgeLine K₀ K L
  simp only [steinbergHodgeFil, le_refl, ↓reduceIte]; exact ite_eq_right (by omega)
/-- The kernel $\ker N = K_0 \cdot e_0$ is $(\varphi, N)$-stable in `steinbergHKModule`. -/
theorem steinbergHKModule_isPhiNStable_ker (p : ℕ) (hp0 : (p : K₀) ≠ 0)
    (k : ℕ) (hk : 2 ≤ k) (α : K₀ˣ) (L : K) :
    (steinbergHKModule p hp0 K k hk α L).IsPhiNStable
      (LinearMap.ker (steinbergMonodromy K₀)) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [ker_steinbergMonodromy_eq_span, Submodule.mem_span_singleton] at hx ⊢
    obtain ⟨c, rfl⟩ := hx; refine ⟨c * (α : K₀), ?_⟩
    symm; change steinbergFrob p hp0 α (c • steinbergE0 K₀) = _
    rw [map_smul, steinbergFrob_e0, smul_smul]
  · change steinbergMonodromy K₀ x ∈ LinearMap.ker (steinbergMonodromy K₀)
    rw [LinearMap.mem_ker.mp hx]; exact Submodule.zero_mem _
/-- Complete classification of $(\varphi, N)$-stable subspaces of `steinbergHKModule`. -/
theorem steinbergHKModule_isPhiNStable_iff (p : ℕ) (hp0 : (p : K₀) ≠ 0)
    (k : ℕ) (hk : 2 ≤ k) (α : K₀ˣ) (L : K) (D' : Submodule K₀ (Fin 2 → K₀)) :
    (steinbergHKModule p hp0 K k hk α L).IsPhiNStable D' ↔
      D' = ⊥ ∨ D' = LinearMap.ker (steinbergMonodromy K₀) ∨ D' = ⊤ := by
  refine ⟨fun hD' ↦ eq_bot_or_ker_or_top_of_monodromy_stable hD'.2, fun hcase ↦ ?_⟩
  rcases hcase with rfl | rfl | rfl
  · exact (steinbergHKModule p hp0 K k hk α L).isPhiNStable_bot
  · exact steinbergHKModule_isPhiNStable_ker p hp0 k hk α L
  · exact (steinbergHKModule p hp0 K k hk α L).isPhiNStable_top
/-- **Scalar rigidity of Steinberg $(\varphi, N)$-automorphisms**: when $(p : K_0) \ne 0, 1$, every
automorphism commuting with $\varphi$ and $N$ is a scalar multiple of the identity. -/
theorem exists_scalar_of_comm_steinbergPhiN {p : ℕ} (hp0 : (p : K₀) ≠ 0)
    (hp1 : (p : K₀) ≠ 1) (α : K₀ˣ) (f : (Fin 2 → K₀) ≃ₗ[K₀] (Fin 2 → K₀))
    (hφ : ∀ v, f (steinbergFrob p hp0 α v) = steinbergFrob p hp0 α (f v))
    (hN : ∀ v, f (steinbergMonodromy K₀ v) = steinbergMonodromy K₀ (f v)) :
    ∃ c : K₀ˣ, f.toLinearMap = (c : K₀) • LinearMap.id := by
  have hpa : ((p : K₀) - 1) * (α : K₀) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hp1) α.ne_zero
  have he0_1 : f (steinbergE0 K₀) 1 = 0 := by
    have h := congr_fun (hφ (steinbergE0 K₀)) 1; rw [steinbergFrob_e0, map_smul] at h
    have h' : (α : K₀) * f (steinbergE0 K₀) 1 =
        ((p : K₀) * (α : K₀)) * f (steinbergE0 K₀) 1 := h
    exact (mul_eq_zero.mp (show ((p : K₀) - 1) * (α : K₀) * f (steinbergE0 K₀) 1 = 0 by
      linear_combination -h')).resolve_left hpa
  have he1_0 : f (steinbergE1 K₀) 0 = 0 := by
    have h := congr_fun (hφ (steinbergE1 K₀)) 0; rw [steinbergFrob_e1, map_smul] at h
    have h' : ((p : K₀) * (α : K₀)) * f (steinbergE1 K₀) 0 =
        (α : K₀) * f (steinbergE1 K₀) 0 := h
    exact (mul_eq_zero.mp (show ((p : K₀) - 1) * (α : K₀) * f (steinbergE1 K₀) 0 = 0 by
      linear_combination h')).resolve_left hpa
  have hdiag : f (steinbergE0 K₀) 0 = f (steinbergE1 K₀) 1 := by
    have h := congr_fun (hN (steinbergE1 K₀)) 0; rwa [steinbergMonodromy_e1] at h
  set c₀ : K₀ := f (steinbergE0 K₀) 0
  have hc0 : c₀ ≠ 0 := fun h0 ↦ one_ne_zero <| congr_fun (f.injective <|
    (by ext i; rcases fin2_eq i with rfl | rfl <;> [exact h0; exact he0_1] :
      f (steinbergE0 K₀) = 0).trans (map_zero f).symm) 0
  refine ⟨Units.mk0 c₀ hc0, LinearMap.ext fun v ↦ ?_⟩
  have hfe0 : f (steinbergE0 K₀) = c₀ • steinbergE0 K₀ := by
    ext j; rcases fin2_eq j with rfl | rfl <;> simp [c₀, he0_1]
  have hfe1 : f (steinbergE1 K₀) = c₀ • steinbergE1 K₀ := by
    ext j; rcases fin2_eq j with rfl | rfl <;> simp [c₀, he1_0, hdiag]
  rw [eq_smul_steinbergE0_add_smul_steinbergE1 K₀ v]
  simp only [LinearEquiv.coe_coe, map_add, map_smul, hfe0, hfe1, LinearMap.smul_apply,
    LinearMap.id_apply, Units.val_mk0]
/-- **Mazur–Teitelbaum $\mathcal{L}$-invariant rigidity**: when $(p : K_0) \ne 0, 1$ and
$k \ge 2$, two Steinberg filtered $(\varphi, N)$-modules are isomorphic iff
$\mathcal{L}_1 = \mathcal{L}_2$. -/
theorem steinbergHKModule_iso_iff_L_eq {p : ℕ} (hp0 : (p : K₀) ≠ 0) (hp1 : (p : K₀) ≠ 1)
    {k : ℕ} (hk : 2 ≤ k) (α : K₀ˣ) (L₁ L₂ : K) :
    (∃ f : (Fin 2 → K₀) ≃ₗ[K₀] (Fin 2 → K₀),
        (∀ v, f ((steinbergHKModule p hp0 K k hk α L₁).frobenius v) =
          (steinbergHKModule p hp0 K k hk α L₂).frobenius (f v)) ∧
        (∀ v, f ((steinbergHKModule p hp0 K k hk α L₁).monodromy v) =
          (steinbergHKModule p hp0 K k hk α L₂).monodromy (f v)) ∧
        ∀ i : ℤ, ((steinbergHKModule p hp0 K k hk α L₁).filtration i).map
          (f.toLinearMap.baseChange K) =
          (steinbergHKModule p hp0 K k hk α L₂).filtration i) ↔ L₁ = L₂ := by
  refine ⟨fun ⟨f, hφ, hN, hfil⟩ ↦ ?_, fun h ↦ h ▸
    ⟨LinearEquiv.refl K₀ _, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ by simp⟩⟩
  obtain ⟨c, hc⟩ := exists_scalar_of_comm_steinbergPhiN hp0 hp1 α f hφ hN
  have hmap_eq : f.toLinearMap.baseChange K = (algebraMap K₀ K c) • LinearMap.id :=
    LinearMap.ext fun z ↦ TensorProduct.inductionOn z
      (fun a v ↦ by
        have hfv : f.toLinearMap v = (c : K₀) • v := by simpa using LinearMap.congr_fun hc v
        simp only [LinearMap.baseChange_tmul, LinearMap.smul_apply, LinearMap.id_apply, hfv,
          TensorProduct.tmul_smul, ← algebraMap_smul K (c : K₀)])
      (fun _ _ hu hv ↦ by simp [hu, hv])
  have htop := hfil ((k : ℤ) - 1)
  rw [steinbergHKModule_fil_top_weight, steinbergHKModule_fil_top_weight, hmap_eq] at htop
  have hfixed : (hodgeLine K₀ K L₁).map ((algebraMap K₀ K (c : K₀)) • LinearMap.id) =
      hodgeLine K₀ K L₁ := by
    ext z; simp only [Submodule.mem_map, LinearMap.smul_apply, LinearMap.id_apply]
    have hcu : algebraMap K₀ K (c : K₀) ≠ 0 := (_root_.map_ne_zero _).mpr c.ne_zero
    exact ⟨fun ⟨w, hw, hzw⟩ ↦ hzw ▸ (hodgeLine K₀ K L₁).smul_mem _ hw, fun hz ↦
      ⟨(algebraMap K₀ K (c : K₀))⁻¹ • z, (hodgeLine K₀ K L₁).smul_mem _ hz,
        smul_inv_smul₀ hcu z⟩⟩
  rw [hfixed] at htop; exact (hodgeLine_inj K₀ K).mp htop

end SteinbergHKModule

/-! ### 3. Weak Admissibility, Atkin–Lehner-Type Slope, and Sharpness Obstructions -/

section WeakAdmissibilityTheory
variable {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀}
variable {K : Type*} [Field K] [Algebra K₀ K]

/-- **Weak admissibility with ramification index $e = v(p) \ge 1$**: $t_{N, v}(M) = e \cdot t_H(M)$
and $e \cdot t_H(D') \le t_{N, v}(D')$ for every $(\varphi, N)$-stable $D' \le D$. -/
def IsWeaklyAdmissibleOfRamIndex {D : Type*} [AddCommGroup D] [Module K₀ D]
    [FiniteDimensional K₀ D] (M : FilteredPhiNModule p K₀ σ K D)
    (v : AddValuation K₀ (WithTop ℤ)) (e : ℕ) : Prop :=
  0 < e ∧ M.newtonEndpoint v = (e : ℤ) * M.hodgeEndpoint ∧
    ∀ (D' : Submodule K₀ D) (hD' : M.IsPhiNStable D'),
      (e : ℤ) * (M.subobject D' hD').hodgeEndpoint ≤ (M.subobject D' hD').newtonEndpoint v
/-- At $e = 1$, `IsWeaklyAdmissibleOfRamIndex M v 1` agrees with `M.IsWeaklyAdmissible v`. -/
theorem isWeaklyAdmissibleOfRamIndex_one_iff {D : Type*} [AddCommGroup D] [Module K₀ D]
    [FiniteDimensional K₀ D] (M : FilteredPhiNModule p K₀ σ K D)
    (v : AddValuation K₀ (WithTop ℤ)) :
    IsWeaklyAdmissibleOfRamIndex M v 1 ↔ M.IsWeaklyAdmissible v := by
  simp only [IsWeaklyAdmissibleOfRamIndex, FilteredPhiNModule.isWeaklyAdmissible_iff,
    Nat.cast_one, one_mul, Nat.zero_lt_one, true_and]

private lemma intVal_of_eq_natCast {v : AddValuation K₀ (WithTop ℤ)} {x : K₀} {e : ℕ}
    (hv : v x = (e : ℤ)) : v.intVal x = (e : ℤ) := by rw [AddValuation.intVal_def, hv]; rfl
private lemma newtonEndpoint_eq_of_frobenius_eq {D : Type*} [AddCommGroup D] [Module K₀ D]
    [FiniteDimensional K₀ D] {M₁ M₂ : FilteredPhiNModule p K₀ σ K D}
    (h : M₁.frobenius = M₂.frobenius) (v : AddValuation K₀ (WithTop ℤ)) :
    M₁.newtonEndpoint v = M₂.newtonEndpoint v := by
  simp only [FilteredPhiNModule.newtonEndpoint_def, h]
private lemma injective_subtype_baseChange (S : Submodule K₀ (Fin 2 → K₀)) :
    Function.Injective (S.subtype.baseChange K) := by
  obtain ⟨r, hr⟩ := S.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr S.injective_subtype)
  have hcomp : (r.baseChange K).comp (S.subtype.baseChange K) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hr, LinearMap.baseChange_id]
  exact Function.LeftInverse.injective fun w ↦ LinearMap.congr_fun hcomp w
private lemma baseChange_mem_span_singleton (S : Submodule K₀ (Fin 2 → K₀))
    (u : Fin 2 → K₀) (hS : S = Submodule.span K₀ {u}) (z : K ⊗[K₀] S) :
    S.subtype.baseChange K z ∈ Submodule.span K {(1 : K) ⊗ₜ[K₀] u} :=
  TensorProduct.inductionOn z
    (fun c x ↦ by
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (by rw [← hS]; exact x.2)
      rw [LinearMap.baseChange_tmul, Submodule.coe_subtype, ← ha, TensorProduct.tmul_smul,
        ← algebraMap_smul K a, show c ⊗ₜ[K₀] u = c • ((1 : K) ⊗ₜ[K₀] u) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_singleton _))))
    (fun _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
private lemma newtonEndpoint_subobject_eigenvector
    {M : FilteredPhiNModule p K₀ (RingEquiv.refl K₀) K (Fin 2 → K₀)}
    {S : Submodule K₀ (Fin 2 → K₀)} (hS : M.IsPhiNStable S)
    {u : Fin 2 → K₀} (hu : u ≠ 0) (hspan : S = Submodule.span K₀ {u})
    {c : K₀} (heig : M.frobenius u = c • u) (v : AddValuation K₀ (WithTop ℤ)) :
    (M.subobject S hS).newtonEndpoint v = v.intVal c := by
  let uS : S := ⟨u, hspan ▸ Submodule.subset_span (Set.mem_singleton u)⟩
  let eS : K₀ ≃ₗ[K₀] S := LinearEquiv.ofBijective
    { toFun := (· • uS), map_add' := fun a b ↦ add_smul a b uS,
      map_smul' := fun a b ↦ smul_assoc a b uS }
    ⟨fun a b hab ↦ sub_eq_zero.mp ((smul_eq_zero.mp (show (a - b) • u = 0 by
        rw [sub_smul, sub_eq_zero]; exact congr_arg Subtype.val hab)).resolve_right hu),
     fun ⟨_, hx⟩ ↦
       let ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (by rw [← hspan]; exact hx)
       ⟨a, Subtype.ext ha⟩⟩
  let bS : Module.Basis Unit K₀ S := (Module.Basis.singleton Unit K₀).map eS
  rw [FilteredPhiNModule.newtonEndpoint_def, LinearEquiv.newtonEndpoint_eq_basis (fun _ ↦ rfl) bS,
    Module.Basis.newtonEndpoint_def, Matrix.det_unique, Module.Basis.semilinearToMatrix_apply]
  have hb0 : bS default = uS := by
    rw [Module.Basis.map_apply, Module.Basis.singleton_apply]; exact one_smul K₀ uS
  have hact : (M.subobject S hS).frobenius.toLinearMap (bS default) = c • bS default := by
    rw [hb0]; exact Subtype.ext heig
  rw [hact, bS.repr.map_smul, bS.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_same]
/-- Exact Newton endpoint of `steinbergHKModule`: $t_{N, v}(D_{\mathrm{st}}) = e + 2 v_0(\alpha)$
when $v(p) = e$. -/
theorem newtonEndpoint_steinbergHKModule {p : ℕ} (hp0 : (p : K₀) ≠ 0) {k : ℕ} (hk : 2 ≤ k)
    (α : K₀ˣ) (L : K) {v : AddValuation K₀ (WithTop ℤ)} {e : ℕ}
    (hv : v (p : K₀) = (e : ℤ)) :
    (steinbergHKModule p hp0 K k hk α L).newtonEndpoint v =
      (e : ℤ) + 2 * v.intVal (α : K₀) := by
  let b := Pi.basisFun K₀ (Fin 2)
  rw [FilteredPhiNModule.newtonEndpoint_def, LinearEquiv.newtonEndpoint_eq_basis (fun _ ↦ rfl) b,
    Module.Basis.newtonEndpoint_def]
  have hmat : b.semilinearToMatrix (steinbergFrob p hp0 α).toLinearMap =
      Matrix.diagonal ![(α : K₀), (p : K₀) * (α : K₀)] := by
    ext i j; rw [Module.Basis.semilinearToMatrix_apply]
    rcases fin2_eq i with rfl | rfl <;> rcases fin2_eq j with rfl | rfl <;>
      simp [b, steinbergFrob, Matrix.diagonal]
  change v.intVal (b.semilinearToMatrix (steinbergFrob p hp0 α).toLinearMap).det = _
  rw [hmat, Matrix.det_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hdet : (α : K₀) * ((p : K₀) * (α : K₀)) =
      (p : K₀) * ((α : K₀) * (α : K₀)) := by ring
  rw [hdet, v.intVal_mul_of_ne_zero hp0 (mul_ne_zero α.ne_zero α.ne_zero),
    v.intVal_mul_of_ne_zero α.ne_zero α.ne_zero, intVal_of_eq_natCast hv]; ring
/-- Exact Hodge endpoint of `steinbergHKModule`: $t_H(D_{\mathrm{st}}) = k - 1$. -/
theorem hodgeEndpoint_steinbergHKModule {p : ℕ} (hp0 : (p : K₀) ≠ 0) {k : ℕ} (hk : 2 ≤ k)
    (α : K₀ˣ) (L : K) :
    (steinbergHKModule p hp0 K k hk α L).hodgeEndpoint = (k : ℤ) - 1 :=
  hodgeEndpoint_steinbergHodgeFil K₀ K hk L

private lemma endpoints_subobject_bot {D : Type*} [AddCommGroup D] [Module K₀ D]
    [FiniteDimensional K₀ D] (M : FilteredPhiNModule p K₀ (RingEquiv.refl K₀) K D)
    (v : AddValuation K₀ (WithTop ℤ)) :
    (M.subobject ⊥ M.isPhiNStable_bot).newtonEndpoint v = 0 ∧
      (M.subobject ⊥ M.isPhiNStable_bot).hodgeEndpoint = 0 := by
  refine ⟨?_, ?_⟩
  · let b0 : Module.Basis Empty K₀ (⊥ : Submodule K₀ D) := Module.Basis.empty _
    rw [FilteredPhiNModule.newtonEndpoint_def,
      LinearEquiv.newtonEndpoint_eq_basis (fun _ ↦ rfl) b0, Module.Basis.newtonEndpoint_def]; simp
  · rw [FilteredPhiNModule.hodgeEndpoint_def, Submodule.hodgeEndpoint_def]
    refine finsum_eq_zero_of_forall_eq_zero fun i ↦ ?_
    have : Subsingleton (K ⊗[K₀] (⊥ : Submodule K₀ D)) := inferInstance
    have h0 : Submodule.zGradedDim (M.subobject ⊥ M.isPhiNStable_bot).filtration i = 0 :=
      Module.finrank_zero_of_subsingleton
    rw [h0]; simp
private lemma endpoints_subobject_top {D : Type*} [AddCommGroup D] [Module K₀ D]
    [FiniteDimensional K₀ D] (M : FilteredPhiNModule p K₀ (RingEquiv.refl K₀) K D)
    (v : AddValuation K₀ (WithTop ℤ)) :
    (M.subobject ⊤ M.isPhiNStable_top).newtonEndpoint v = M.newtonEndpoint v ∧
      (M.subobject ⊤ M.isPhiNStable_top).hodgeEndpoint = M.hodgeEndpoint := by
  let eTop : (⊤ : Submodule K₀ D) ≃ₗ[K₀] D := Submodule.topEquiv
  refine ⟨?_, Submodule.hodgeEndpoint_pullback_linearEquiv
    (eTop.baseChange K₀ K (⊤ : Submodule K₀ D) D) M.filtration⟩
  let bD := Module.finBasis K₀ D; let bT := bD.map eTop.symm
  rw [FilteredPhiNModule.newtonEndpoint_def, FilteredPhiNModule.newtonEndpoint_def,
    LinearEquiv.newtonEndpoint_eq_basis (fun _ ↦ rfl) bT,
    LinearEquiv.newtonEndpoint_eq_basis (fun _ ↦ rfl) bD,
    Module.Basis.newtonEndpoint_def, Module.Basis.newtonEndpoint_def]
  have hmat : bT.semilinearToMatrix (M.subobject ⊤ M.isPhiNStable_top).frobenius.toLinearMap =
      bD.semilinearToMatrix M.frobenius.toLinearMap := by
    ext i j; rw [Module.Basis.semilinearToMatrix_apply, Module.Basis.semilinearToMatrix_apply]
    have hrepr : ∀ x : (⊤ : Submodule K₀ D), bT.repr x = bD.repr (eTop x) := fun x ↦ by
      simp [bT, Module.Basis.map_repr]
    rw [hrepr]; rfl
  rw [hmat]
/-- Exact Newton endpoint of $\ker N \le D_{\mathrm{st}}$: $t_{N, v}(\ker N) = v_0(\alpha)$. -/
theorem newtonEndpoint_steinbergHKModule_ker {p : ℕ} (hp0 : (p : K₀) ≠ 0) {k : ℕ}
    (hk : 2 ≤ k) (α : K₀ˣ) (L : K) (v : AddValuation K₀ (WithTop ℤ)) :
    ((steinbergHKModule p hp0 K k hk α L).subobject (LinearMap.ker (steinbergMonodromy K₀))
      (steinbergHKModule_isPhiNStable_ker p hp0 k hk α L)).newtonEndpoint v =
      v.intVal (α : K₀) :=
  newtonEndpoint_subobject_eigenvector (steinbergHKModule_isPhiNStable_ker p hp0 k hk α L)
    (fun h0 ↦ one_ne_zero (congr_fun h0 0)) ker_steinbergMonodromy_eq_span
    (steinbergFrob_e0 p hp0 α) v
/-- Exact Hodge endpoint of $\ker N \le D_{\mathrm{st}}$: $t_H(\ker N) = 0$. -/
theorem hodgeEndpoint_steinbergHKModule_ker {p : ℕ} (hp0 : (p : K₀) ≠ 0) {k : ℕ}
    (hk : 2 ≤ k) (α : K₀ˣ) (L : K) :
    ((steinbergHKModule p hp0 K k hk α L).subobject (LinearMap.ker (steinbergMonodromy K₀))
      (steinbergHKModule_isPhiNStable_ker p hp0 k hk α L)).hodgeEndpoint = 0 := by
  let Kker := LinearMap.ker (steinbergMonodromy K₀)
  let hK := steinbergHKModule_isPhiNStable_ker (K := K) p hp0 k hk α L
  have hfil : ((steinbergHKModule p hp0 K k hk α L).subobject Kker hK).filtration =
      Submodule.stepZFiltration K (K ⊗[K₀] Kker) 0 := funext fun i ↦ by
    change (steinbergHodgeFil K₀ K k L i).comap (Kker.subtype.baseChange K) =
      if i ≤ 0 then ⊤ else ⊥
    simp only [steinbergHodgeFil]; split_ifs with h0 hk1
    · exact Submodule.comap_top _
    · exact eq_bot_iff.mpr fun z hz ↦ (Submodule.mem_bot K).mpr <|
        injective_subtype_baseChange Kker <| (Submodule.mem_bot K).mp <|
          hodgeLine_inf_ker_eq_bot K₀ K L ▸
            ⟨hz, baseChange_mem_span_singleton Kker _ ker_steinbergMonodromy_eq_span z⟩
    · exact eq_bot_iff.mpr fun z hz ↦ (Submodule.mem_bot K).mpr <|
        injective_subtype_baseChange Kker ((Submodule.mem_bot K).mp hz)
  rw [FilteredPhiNModule.hodgeEndpoint_def, hfil, Submodule.hodgeEndpoint_stepZFiltration, zero_mul]
/-- **Exact weak admissibility criterion for `steinbergHKModule`**: at ramification index
$e = v(p) \ge 1$, $D_{\mathrm{st}}(p, k, \alpha, \mathcal{L})$ ($k \ge 2$) is weakly admissible
iff $2 v_0(\alpha) = e (k - 2)$, independently of $\mathcal{L} \in K$. -/
theorem isWeaklyAdmissibleOfRamIndex_steinbergHKModule_iff {p : ℕ} (hp0 : (p : K₀) ≠ 0)
    {k : ℕ} (hk : 2 ≤ k) (α : K₀ˣ) (L : K) {v : AddValuation K₀ (WithTop ℤ)} {e : ℕ}
    (he : 0 < e) (hv : v (p : K₀) = (e : ℤ)) :
    IsWeaklyAdmissibleOfRamIndex (steinbergHKModule p hp0 K k hk α L) v e ↔
      2 * v.intVal (α : K₀) = (e : ℤ) * ((k : ℤ) - 2) := by
  let M := steinbergHKModule p hp0 K k hk α L
  have hN := newtonEndpoint_steinbergHKModule (K := K) hp0 hk α L hv
  have hH := hodgeEndpoint_steinbergHKModule (K := K) hp0 hk α L
  refine ⟨fun hadm ↦ by have heq := hadm.2.1; rw [hN, hH] at heq; linarith, fun hslope ↦ ?_⟩
  refine ⟨he, by rw [hN, hH]; linarith, fun D' hD' ↦ ?_⟩
  rcases (steinbergHKModule_isPhiNStable_iff p hp0 k hk α L D').mp hD' with rfl | rfl | rfl
  · obtain ⟨hbN, hbH⟩ := endpoints_subobject_bot M v; rw [hbN, hbH, mul_zero]
  · rw [hodgeEndpoint_steinbergHKModule_ker, newtonEndpoint_steinbergHKModule_ker, mul_zero]
    have : (0 : ℤ) ≤ (k : ℤ) - 2 := by omega
    have : (0 : ℤ) ≤ (e : ℤ) := Nat.cast_nonneg e; nlinarith
  · obtain ⟨htN, htH⟩ := endpoints_subobject_top M v; rw [htN, htH, hN, hH]; linarith
/-- Unramified ($e = 1$) specialization of weak admissibility for `steinbergHKModule`. -/
theorem isWeaklyAdmissible_steinbergHKModule_iff {p : ℕ} (hp0 : (p : K₀) ≠ 0)
    {k : ℕ} (hk : 2 ≤ k) (α : K₀ˣ) (L : K) {v : AddValuation K₀ (WithTop ℤ)}
    (hv : v (p : K₀) = (1 : ℤ)) :
    (steinbergHKModule p hp0 K k hk α L).IsWeaklyAdmissible v ↔
      2 * v.intVal (α : K₀) = (k : ℤ) - 2 := by
  rw [← isWeaklyAdmissibleOfRamIndex_one_iff,
    isWeaklyAdmissibleOfRamIndex_steinbergHKModule_iff hp0 hk α L Nat.zero_lt_one hv,
    Nat.cast_one, one_mul]
/-- Every Dirichlet character value at an integer coprime to its modulus has valuation $0$. -/
theorem addValuation_dirichletChar_eq_zero {M : ℕ} [NeZero M] (χ : DirichletCharacter K₀ M)
    {a : ℕ} (ha : Nat.Coprime a M) (v : AddValuation K₀ (WithTop ℤ)) :
    v (χ (a : ZMod M)) = 0 := by
  have hu : IsUnit (a : ZMod M) := (ZMod.isUnit_iff_coprime a M).mpr ha
  have hχpow : (χ (a : ZMod M)) ^ Fintype.card (ZMod M)ˣ = 1 := by
    rw [← hu.unit_spec, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one,
      Units.val_one, map_one]
  have hχne : χ (a : ZMod M) ≠ 0 := fun h0 ↦
    zero_ne_one (by rwa [h0, zero_pow (Nat.ne_of_gt Fintype.card_pos)] at hχpow)
  have hv0 : v.intVal (χ (a : ZMod M)) = 0 := (mul_eq_zero.mp (by
    rw [← v.intVal_pow_of_ne_zero hχne, hχpow, v.intVal_one])).resolve_left
    (ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos))
  rw [← v.coe_intVal_of_ne_zero hχne, hv0, WithTop.coe_zero]
/-- **Atkin–Lehner Steinberg slope formula**: $p \nmid \mathrm{cond}(\chi)$ and
$\alpha^2 = \chi_0(p)\,p^{k - 2}$ imply $2 v_0(\alpha) = e (k - 2)$ when $v(p) = e$. -/
theorem intVal_of_atkinLehner_steinberg {p N k : ℕ} [NeZero N] (hp : p.Prime)
    (hp0 : (p : K₀) ≠ 0) (hk : 2 ≤ k) (χ : DirichletCharacter K₀ N)
    (hcond : ¬ p ∣ χ.conductor) (α : K₀ˣ) {v : AddValuation K₀ (WithTop ℤ)} {e : ℕ}
    (hv : v (p : K₀) = (e : ℤ))
    (hAL : (α : K₀) ^ 2 = χ.primitiveCharacter (p : ZMod χ.conductor) * (p : K₀) ^ (k - 2)) :
    2 * v.intVal (α : K₀) = (e : ℤ) * ((k : ℤ) - 2) := by
  have _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hχv := addValuation_dirichletChar_eq_zero χ.primitiveCharacter
    (hp.coprime_iff_not_dvd.mpr hcond) v
  have hχne : χ.primitiveCharacter (p : ZMod χ.conductor) ≠ 0 := fun h0 ↦
    WithTop.top_ne_zero (by rwa [h0, v.map_zero] at hχv)
  have hleft := v.intVal_pow_of_ne_zero α.ne_zero 2
  rw [hAL, v.intVal_mul_of_ne_zero hχne (pow_ne_zero (k - 2) hp0),
    show v.intVal (χ.primitiveCharacter (p : ZMod χ.conductor)) = 0 by
      rw [AddValuation.intVal_def, hχv]; rfl, zero_add,
    v.intVal_pow_of_ne_zero hp0 (k - 2), intVal_of_eq_natCast hv,
    show ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 by omega] at hleft
  push_cast at hleft; linarith [mul_comm (e : ℤ) ((k : ℤ) - 2)]
/-- **Weak admissibility from the Atkin–Lehner slope relation**: for a prime $p$, $k \ge 2$, a
Dirichlet character $\chi \pmod N$ with $p \nmid \mathrm{cond}(\chi)$, and $\alpha \in K_0^\times$
satisfying $\alpha^2 = \chi_0(p)\,p^{k - 2}$, `steinbergHKModule` is weakly admissible of index
$e = v(p) > 0$ for every $\mathcal{L} \in K$. -/
theorem isWeaklyAdmissibleOfRamIndex_steinbergHKModule_of_newform {p N k : ℕ} [NeZero N]
    (hp : p.Prime) (hp0 : (p : K₀) ≠ 0) (hk : 2 ≤ k) (χ : DirichletCharacter K₀ N)
    (hcond : ¬ p ∣ χ.conductor) (α : K₀ˣ) (L : K) {v : AddValuation K₀ (WithTop ℤ)}
    {e : ℕ} (he : 0 < e) (hv : v (p : K₀) = (e : ℤ))
    (hAL : (α : K₀) ^ 2 = χ.primitiveCharacter (p : ZMod χ.conductor) * (p : K₀) ^ (k - 2)) :
    IsWeaklyAdmissibleOfRamIndex (steinbergHKModule p hp0 K k hk α L) v e :=
  (isWeaklyAdmissibleOfRamIndex_steinbergHKModule_iff hp0 hk α L he hv).mpr
    (intVal_of_atkinLehner_steinberg hp hp0 hk χ hcond α hv hAL)
/-- **Higher-weight irreducibility ($k \ge 3$)**: every proper nonzero $(\varphi, N)$-stable
subspace $D' \le D_{\mathrm{st}}$ satisfies $e \cdot t_H(D') < t_{N, v}(D')$. -/
theorem higherWeight_strict_admissible {p : ℕ} (hp0 : (p : K₀) ≠ 0) {k : ℕ} (hk3 : 3 ≤ k)
    (α : K₀ˣ) (L : K) {v : AddValuation K₀ (WithTop ℤ)} {e : ℕ} (he : 0 < e)
    (hslope : 2 * v.intVal (α : K₀) = (e : ℤ) * ((k : ℤ) - 2))
    {D' : Submodule K₀ (Fin 2 → K₀)}
    (hD' : (steinbergHKModule p hp0 K k (by omega) α L).IsPhiNStable D')
    (hbot : D' ≠ ⊥) (htop : D' ≠ ⊤) :
    (e : ℤ) * ((steinbergHKModule p hp0 K k (by omega) α L).subobject D' hD').hodgeEndpoint <
      ((steinbergHKModule p hp0 K k (by omega) α L).subobject D' hD').newtonEndpoint v := by
  rcases (steinbergHKModule_isPhiNStable_iff p hp0 k (by omega) α L D').mp hD' with
    rfl | rfl | rfl
  · exact (hbot rfl).elim
  · rw [hodgeEndpoint_steinbergHKModule_ker, newtonEndpoint_steinbergHKModule_ker, mul_zero]
    have : (0 : ℤ) < (e : ℤ) := Nat.cast_pos.mpr he
    have : (0 : ℤ) < (k : ℤ) - 2 := by omega
    nlinarith
  · exact (htop rfl).elim
/-- **Weight-$2$ ordinary boundary**: at $k = 2$, $\ker N$ attains equality
$e \cdot t_H(\ker N) = 0 = t_{N, v}(\ker N)$. -/
theorem weightTwo_ker_attains_equality {p : ℕ} (hp0 : (p : K₀) ≠ 0) (α : K₀ˣ) (L : K)
    {v : AddValuation K₀ (WithTop ℤ)} {e : ℕ}
    (hslope : 2 * v.intVal (α : K₀) = (e : ℤ) * ((2 : ℤ) - 2)) :
    (e : ℤ) * ((steinbergHKModule p hp0 K 2 le_rfl α L).subobject
        (LinearMap.ker (steinbergMonodromy K₀))
        (steinbergHKModule_isPhiNStable_ker p hp0 2 le_rfl α L)).hodgeEndpoint =
      ((steinbergHKModule p hp0 K 2 le_rfl α L).subobject
        (LinearMap.ker (steinbergMonodromy K₀))
        (steinbergHKModule_isPhiNStable_ker p hp0 2 le_rfl α L)).newtonEndpoint v := by
  rw [hodgeEndpoint_steinbergHKModule_ker, newtonEndpoint_steinbergHKModule_ker, mul_zero]; linarith
end WeakAdmissibilityTheory
section SharpnessObstructions
/-- Forbidden Hodge filtration placing $\mathrm{Fil}^{k - 1}$ on $K \cdot (1 \otimes e_0)$. -/
@[expose] def forbiddenKerFil (K₀ : Type*) [Field K₀] (K : Type*) [Field K] [Algebra K₀ K]
    (k : ℕ) : ℤ → Submodule K (K ⊗[K₀] (Fin 2 → K₀)) :=
  fun i ↦ if i ≤ 0 then ⊤ else if i ≤ (k : ℤ) - 1 then
    Submodule.span K {steinbergTensorE0 K₀ K} else ⊥
/-- Adapted basis for `forbiddenKerFil` ($k \ge 2$). -/
theorem isAdaptedZBasis_forbiddenKerFil (K₀ : Type*) [Field K₀] (K : Type*) [Field K]
    [Algebra K₀ K] {k : ℕ} (hk : 2 ≤ k) :
    Submodule.IsAdaptedZBasis (forbiddenKerFil K₀ K k)
      (steinbergTensorBasis K₀ K) ![(k : ℤ) - 1, 0] := fun i ↦ by
  simp only [forbiddenKerFil]; split_ifs with h0 hk1
  · rw [show {s : Fin 2 | i ≤ (![(k : ℤ) - 1, 0] : Fin 2 → ℤ) s} = Set.univ by
      ext s; rcases fin2_eq s with rfl | rfl <;> simp <;> omega,
      Set.image_univ, (steinbergTensorBasis K₀ K).span_eq]
  · rw [show {s : Fin 2 | i ≤ (![(k : ℤ) - 1, 0] : Fin 2 → ℤ) s} = {0} by
      ext s; rcases fin2_eq s with rfl | rfl <;> simp <;> omega,
      Set.image_singleton, steinbergTensorBasis_zero]
  · rw [show {s : Fin 2 | i ≤ (![(k : ℤ) - 1, 0] : Fin 2 → ℤ) s} = ∅ by
      ext s; rcases fin2_eq s with rfl | rfl <;> simp <;> omega,
      Set.image_empty, Submodule.span_empty]
variable {p : ℕ} {K₀ : Type*} [Field K₀] {K : Type*} [Field K] [Algebra K₀ K]
private lemma hodgeEndpoint_subobject_topStep
    {M : FilteredPhiNModule p K₀ (RingEquiv.refl K₀) K (Fin 2 → K₀)}
    {S : Submodule K₀ (Fin 2 → K₀)} (hS : M.IsPhiNStable S)
    {u : Fin 2 → K₀} (hu : u ≠ 0) (hspan : S = Submodule.span K₀ {u})
    {k : ℕ} (hk : 2 ≤ k) (hfil : ∀ i, M.filtration i = if i ≤ 0 then ⊤
      else if i ≤ (k : ℤ) - 1 then Submodule.span K {(1 : K) ⊗ₜ[K₀] u} else ⊥) :
    (M.subobject S hS).hodgeEndpoint = (k : ℤ) - 1 := by
  have hstep : (M.subobject S hS).filtration =
      Submodule.stepZFiltration K (K ⊗[K₀] S) ((k : ℤ) - 1) := funext fun i ↦ by
    simp only [FilteredPhiNModule.subobject_filtration, Submodule.pullbackZFiltration_apply,
      Submodule.stepZFiltration_apply, hfil i]
    by_cases h0 : i ≤ 0
    · rw [ite_eq_left h0, ite_eq_left (by omega : i ≤ (k : ℤ) - 1)]
      exact Submodule.comap_top _
    · by_cases hk1 : i ≤ (k : ℤ) - 1
      · rw [ite_eq_right h0, ite_eq_left hk1, ite_eq_left hk1, eq_top_iff]
        exact fun z _ ↦ baseChange_mem_span_singleton S u hspan z
      · rw [ite_eq_right h0, ite_eq_right hk1, ite_eq_right hk1, eq_bot_iff]
        exact fun z hz ↦ (Submodule.mem_bot K).mpr <|
          injective_subtype_baseChange S ((Submodule.mem_bot K).mp hz)
  rw [FilteredPhiNModule.hodgeEndpoint_def, hstep, Submodule.hodgeEndpoint_stepZFiltration,
    Module.finrank_baseChange, hspan, finrank_span_singleton hu]; ring
/-- **Sharpness obstruction (transversality to $\ker N$)**: placing $\mathrm{Fil}^{k - 1}$ on
$K \cdot (1 \otimes e_0)$ destroys weak admissibility for every $k \ge 2$. -/
theorem not_isWeaklyAdmissible_forbidden_ker_line {p : ℕ} (hp0 : (p : K₀) ≠ 0)
    {k : ℕ} (hk : 2 ≤ k) (α : K₀ˣ) {v : AddValuation K₀ (WithTop ℤ)} {e : ℕ}
    (he : 0 < e) (hv : v (p : K₀) = (e : ℤ)) :
    let M : FilteredPhiNModule p K₀ (RingEquiv.refl K₀) K (Fin 2 → K₀) :=
      { frobenius := steinbergFrob p hp0 α, monodromy := steinbergMonodromy K₀
        filtration := forbiddenKerFil K₀ K k
        monodromy_nilpotent := ⟨2, steinbergMonodromy_sq⟩
        monodromy_frobenius := fun x ↦
          LinearMap.congr_fun (steinbergMonodromy_comp_frob p hp0 α) x
        filtration_exhaustiveSeparatedDecreasing :=
          (isAdaptedZBasis_forbiddenKerFil K₀ K hk).isExhaustiveSeparatedDecreasing }
    ¬ IsWeaklyAdmissibleOfRamIndex M v e := by
  intro M hadm
  have hNM : M.newtonEndpoint v = (e : ℤ) + 2 * v.intVal (α : K₀) :=
    (newtonEndpoint_eq_of_frobenius_eq
      (M₂ := steinbergHKModule p hp0 K k hk α (0 : K)) rfl v).trans
      (newtonEndpoint_steinbergHKModule hp0 hk α (0 : K) hv)
  have hHM : M.hodgeEndpoint = (k : ℤ) - 1 := by
    rw [FilteredPhiNModule.hodgeEndpoint_def,
      (isAdaptedZBasis_forbiddenKerFil K₀ K hk).hodgeEndpoint_eq_sum, Fin.sum_univ_two]; simp
  let Kker := LinearMap.ker (steinbergMonodromy K₀)
  have hK : M.IsPhiNStable Kker := steinbergHKModule_isPhiNStable_ker p hp0 k hk α (0 : K)
  have hNker := newtonEndpoint_subobject_eigenvector hK (fun h0 ↦ one_ne_zero (congr_fun h0 0))
    ker_steinbergMonodromy_eq_span (steinbergFrob_e0 p hp0 α) v
  have hHker := hodgeEndpoint_subobject_topStep hK (fun h0 ↦ one_ne_zero (congr_fun h0 0))
    ker_steinbergMonodromy_eq_span hk (fun _ ↦ rfl)
  have h1 := hadm.2.1; have hineq := hadm.2.2 Kker hK; rw [hNM, hHM] at h1
  rw [hNker, hHker] at hineq; have : (0 : ℤ) < (e : ℤ) := Nat.cast_pos.mpr he; nlinarith
/-- **Sharpness obstruction (necessity of $N \ne 0$ in higher weight $k \ge 3$)**: setting $N = 0$
with $\mathcal{L} = 0$ makes $K_0 \cdot e_1$ destabilizing ($t_H = k - 1 > k / 2 = t_N$). -/
theorem not_isWeaklyAdmissible_split_crystalline_higher_weight {p : ℕ} (hp0 : (p : K₀) ≠ 0)
    {k : ℕ} (hk3 : 3 ≤ k) (α : K₀ˣ) {v : AddValuation K₀ (WithTop ℤ)} {e : ℕ}
    (he : 0 < e) (hv : v (p : K₀) = (e : ℤ)) :
    let M : FilteredPhiNModule p K₀ (RingEquiv.refl K₀) K (Fin 2 → K₀) :=
      { frobenius := steinbergFrob p hp0 α, monodromy := 0
        filtration := steinbergHodgeFil K₀ K k (0 : K), monodromy_nilpotent := IsNilpotent.zero
        monodromy_frobenius := fun _ ↦ by
          change (0 : Fin 2 → K₀) = (p : K₀) • steinbergFrob p hp0 α 0
          rw [map_zero, smul_zero]
        filtration_exhaustiveSeparatedDecreasing :=
          isExhaustiveSeparatedDecreasing_steinbergHodgeFil K₀ K (by omega) (0 : K) }
    ¬ IsWeaklyAdmissibleOfRamIndex M v e := by
  intro M hadm
  have hNM : M.newtonEndpoint v = (e : ℤ) + 2 * v.intVal (α : K₀) :=
    (newtonEndpoint_eq_of_frobenius_eq
      (M₂ := steinbergHKModule p hp0 K k (by omega) α (0 : K)) rfl v).trans
      (newtonEndpoint_steinbergHKModule hp0 (by omega) α (0 : K) hv)
  have hHM : M.hodgeEndpoint = (k : ℤ) - 1 :=
    hodgeEndpoint_steinbergHodgeFil K₀ K (by omega : 2 ≤ k) (0 : K)
  let L1 : Submodule K₀ (Fin 2 → K₀) := Submodule.span K₀ {steinbergE1 K₀}
  have hL1 : M.IsPhiNStable L1 :=
    ⟨fun x hx ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      change steinbergFrob p hp0 α (c • steinbergE1 K₀) ∈ L1
      rw [map_smul, steinbergFrob_e1, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)),
     fun _ _ ↦ Submodule.zero_mem _⟩
  have he1ne : steinbergE1 K₀ ≠ 0 := fun h0 ↦ one_ne_zero (congr_fun h0 1)
  have hNL1 : (M.subobject L1 hL1).newtonEndpoint v = (e : ℤ) + v.intVal (α : K₀) := by
    rw [newtonEndpoint_subobject_eigenvector hL1 he1ne rfl (steinbergFrob_e1 p hp0 α) v,
      v.intVal_mul_of_ne_zero hp0 α.ne_zero, intVal_of_eq_natCast hv]
  have hHL1 := hodgeEndpoint_subobject_topStep hL1 he1ne rfl (k := k) (by omega) fun i ↦ by
    simp [M, steinbergHodgeFil, hodgeLine, hodgeLineVec, steinbergTensorE1]
  have h1 := hadm.2.1; have hineq := hadm.2.2 L1 hL1; rw [hNM, hHM] at h1
  rw [hNL1, hHL1] at hineq; have : (0 : ℤ) < (e : ℤ) := Nat.cast_pos.mpr he; nlinarith

end SharpnessObstructions

/-! ### 4. Fontaine's `WD` Functor and Weil–Deligne Invariants of `steinbergHKModule` -/

section SaitoCarayolCompatibility
variable {K₀ : Type*} [Field K₀] {W : Type*} [Group W]

/-- Unramified character $w \mapsto u^{\deg(w)}$ on a Weil group $W$. -/
@[expose] def unramifiedChar (deg : W →* Multiplicative ℤ) (u : K₀ˣ) : W →* K₀ˣ where
  toFun w := u ^ (Multiplicative.toAdd (deg w))
  map_one' := by simp
  map_mul' _ _ := by simp [zpow_add]
/-- Any subgroup $I \le \ker(\deg)$ lies in the kernel of `unramifiedChar deg u`. -/
theorem le_ker_unramifiedChar {deg : W →* Multiplicative ℤ} (u : K₀ˣ) {I : Subgroup W}
    (hI : I ≤ deg.ker) : I ≤ (unramifiedChar deg u).ker := fun i hi ↦ by
  change unramifiedChar deg u i = 1; simp [unramifiedChar, MonoidHom.mem_ker.mp (hI hi)]
/-- Local Weil norm character $\nu_p(w) = p^{-\deg(w)}$. -/
@[expose] def weilNormChar (p : ℕ) (hp0 : (p : K₀) ≠ 0) (deg : W →* Multiplicative ℤ) :
    W →* K₀ˣ := unramifiedChar deg (Units.mk0 (p : K₀) hp0)⁻¹
private def toSelfLinearEquiv {D : Type*} [AddCommGroup D] [Module K₀ D]
    (f : D ≃ₛₗ[(RingEquiv.refl K₀).toRingHom] D) : D ≃ₗ[K₀] D :=
  { f with map_smul' := f.map_smul' }
/-- **Fontaine's Weil–Deligne functor**: sends $M$ ($\sigma = \mathrm{id}_{K_0}$) to
$(\rho_{\mathrm{WD}}(w) = \varphi^{\deg(w)}, N)$ with norm character `weilNormChar`. -/
def filteredPhiNToWD {p : ℕ} (hp0 : (p : K₀) ≠ 0) (deg : W →* Multiplicative ℤ)
    {K : Type*} [Field K] [Algebra K₀ K] {D : Type*} [AddCommGroup D] [Module K₀ D]
    (M : FilteredPhiNModule p K₀ (RingEquiv.refl K₀) K D) :
    WDRep K₀ (weilNormChar p hp0 deg) D where
  rho :=
    { toFun := fun w ↦ toSelfLinearEquiv M.frobenius ^ (Multiplicative.toAdd (deg w))
      map_one' := by simp
      map_mul' := fun w₁ w₂ ↦ by simp [zpow_add] }
  monodromy := M.monodromy
  comm_monodromy := fun w ↦ by
    set φ : D ≃ₗ[K₀] D := toSelfLinearEquiv M.frobenius
    have hstep1 : (φ : Module.End K₀ D) ∘ₗ M.monodromy =
        (p : K₀)⁻¹ • (M.monodromy ∘ₗ (φ : Module.End K₀ D)) :=
      LinearMap.ext fun x ↦ by
        change M.frobenius (M.monodromy x) = (p : K₀)⁻¹ • M.monodromy (M.frobenius x)
        rw [M.monodromy_frobenius x, inv_smul_smul₀ hp0]
    have hstep_inv : ((φ⁻¹ : D ≃ₗ[K₀] D) : Module.End K₀ D) ∘ₗ M.monodromy =
        (p : K₀) • (M.monodromy ∘ₗ ((φ⁻¹ : D ≃ₗ[K₀] D) : Module.End K₀ D)) :=
      LinearMap.ext fun x ↦ φ.injective <| by
        have hc := M.monodromy_frobenius (φ.symm x); rw [show M.frobenius (φ.symm x) = x from
          φ.apply_symm_apply x] at hc
        change φ (φ.symm (M.monodromy x)) = φ ((p : K₀) • M.monodromy (φ.symm x))
        rw [φ.apply_symm_apply, map_smul]; exact hc
    have hpow_z : ∀ n : ℤ,
        ((φ ^ n : D ≃ₗ[K₀] D) : Module.End K₀ D) ∘ₗ M.monodromy =
          ((p : K₀)⁻¹ ^ n) •
            (M.monodromy ∘ₗ ((φ ^ n : D ≃ₗ[K₀] D) : Module.End K₀ D)) := fun n ↦ by
      induction n using Int.induction_on with
      | zero => simp
      | succ m ih =>
        rw [zpow_add_one, LinearEquiv.coe_toLinearMap_mul, Module.End.mul_eq_comp,
          LinearMap.comp_assoc, hstep1, LinearMap.comp_smul, ← LinearMap.comp_assoc, ih,
          LinearMap.smul_comp, smul_smul, LinearMap.comp_assoc,
          zpow_add_one₀ (inv_ne_zero hp0), mul_comm]
      | pred m ih =>
        rw [zpow_sub_one, LinearEquiv.coe_toLinearMap_mul, Module.End.mul_eq_comp,
          LinearMap.comp_assoc, hstep_inv, LinearMap.comp_smul, ← LinearMap.comp_assoc, ih,
          LinearMap.smul_comp, smul_smul, LinearMap.comp_assoc,
          zpow_sub_one₀ (inv_ne_zero hp0), inv_inv, mul_comm]
    simpa [weilNormChar, unramifiedChar] using hpow_z (Multiplicative.toAdd (deg w))
  nilpotent_monodromy := M.monodromy_nilpotent
/-- `filteredPhiNToWD` forgets the Mazur–Teitelbaum Hodge parameter $\mathcal{L}$. -/
theorem filteredPhiNToWD_steinberg_indep_L {p : ℕ} (hp0 : (p : K₀) ≠ 0)
    (deg : W →* Multiplicative ℤ) {K : Type*} [Field K] [Algebra K₀ K]
    {k : ℕ} (hk : 2 ≤ k) (α : K₀ˣ) (L₁ L₂ : K) :
    filteredPhiNToWD hp0 deg (steinbergHKModule p hp0 K k hk α L₁) =
      filteredPhiNToWD hp0 deg (steinbergHKModule p hp0 K k hk α L₂) := by
  unfold filteredPhiNToWD steinbergHKModule; rfl
/-- Unramified character $\chi_{p\alpha}(w) = (p\alpha)^{\deg(w)}$ twisting `specialRep` to
$\mathrm{Sp}_2(\alpha)$. -/
@[expose] def steinbergWDChar (p : ℕ) (hp0 : (p : K₀) ≠ 0) (deg : W →* Multiplicative ℤ)
    (α : K₀ˣ) : W →* K₀ˣ := unramifiedChar deg (Units.mk0 (p : K₀) hp0 * α)
private lemma steinbergFrob_zpow_apply (p : ℕ) (hp0 : (p : K₀) ≠ 0) (α : K₀ˣ) (n : ℤ)
    (v : Fin 2 → K₀) :
    ((steinbergFrob p hp0 α ^ n : (Fin 2 → K₀) ≃ₗ[K₀] (Fin 2 → K₀)) v) =
      ![(α : K₀) ^ n * v 0, ((p : K₀) * (α : K₀)) ^ n * v 1] := by
  induction n using Int.induction_on generalizing v with
  | zero => ext i; rcases fin2_eq i with rfl | rfl <;> simp
  | succ m ih =>
    rw [zpow_add_one, mul_apply_eq_comp, ih]; ext i; rcases fin2_eq i with rfl | rfl
    · change (α : K₀) ^ (m : ℤ) * ((α : K₀) * v 0) = (α : K₀) ^ ((m : ℤ) + 1) * v 0
      rw [zpow_add_one₀ α.ne_zero]; ring
    · change ((p : K₀) * (α : K₀)) ^ (m : ℤ) * (((p : K₀) * (α : K₀)) * v 1) =
        ((p : K₀) * (α : K₀)) ^ ((m : ℤ) + 1) * v 1
      rw [zpow_add_one₀ (mul_ne_zero hp0 α.ne_zero)]; ring
  | pred m ih =>
    rw [zpow_sub_one, mul_apply_eq_comp, ih]; ext i; rcases fin2_eq i with rfl | rfl
    · change (α : K₀) ^ (-((m : ℤ))) * (((α⁻¹ : K₀ˣ) : K₀) * v 0) =
        (α : K₀) ^ (-((m : ℤ)) - 1) * v 0
      rw [Units.val_inv_eq_inv_val, zpow_sub_one₀ α.ne_zero]; ring
    · change ((p : K₀) * (α : K₀)) ^ (-((m : ℤ))) *
          ((p : K₀)⁻¹ * ((α⁻¹ : K₀ˣ) : K₀) * v 1) =
        ((p : K₀) * (α : K₀)) ^ (-((m : ℤ)) - 1) * v 1
      rw [Units.val_inv_eq_inv_val, zpow_sub_one₀ (mul_ne_zero hp0 α.ne_zero), mul_inv]; ring
/-- Explicit Weil–Deligne isomorphism from `filteredPhiNToWD hp0 deg (steinbergHKModule ...)` to
the twisted $2$-dimensional special representation $\mathrm{Sp}_2(\alpha)$. -/
def saitoCarayolWDIso {p : ℕ} (hp0 : (p : K₀) ≠ 0) (deg : W →* Multiplicative ℤ)
    {K : Type*} [Field K] [Algebra K₀ K] {k : ℕ} (hk : 2 ≤ k) (α : K₀ˣ) (L : K) :
    WDIso (filteredPhiNToWD hp0 deg (steinbergHKModule p hp0 K k hk α L))
      (twistedSpecialRep K₀ (weilNormChar p hp0 deg) (steinbergWDChar p hp0 deg α) 2) where
  toLinearEquiv :=
    { toFun := fun v i ↦ if i.1 = 0 then v 1 else v 0
      invFun := fun u i ↦ if i.1 = 0 then u ⟨1, by decide⟩ else u ⟨0, by decide⟩
      left_inv := fun _ ↦ funext fun i ↦ by rcases fin2_eq i with rfl | rfl <;> rfl
      right_inv := fun _ ↦ funext fun i ↦ by rcases fin2_eq i with rfl | rfl <;> rfl
      map_add' := fun _ _ ↦ funext fun i ↦ by rcases fin2_eq i with rfl | rfl <;> rfl
      map_smul' := fun _ _ ↦ funext fun i ↦ by rcases fin2_eq i with rfl | rfl <;> rfl }
  map_rho := fun w v ↦ funext fun i ↦ by
    have hfeq : toSelfLinearEquiv (steinbergHKModule p hp0 K k hk α L).frobenius =
        steinbergFrob p hp0 α := LinearEquiv.ext fun _ ↦ rfl
    change _ = ((specialRep K₀ (weilNormChar p hp0 deg) 2).twistByChar
        (steinbergWDChar p hp0 deg α)).rho w _ i
    rw [WDRep.twistByChar_rho_apply, Pi.smul_apply, smul_eq_mul, specialRep_rho_apply]
    dsimp only [filteredPhiNToWD, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      MonoidHom.coe_mk, OneHom.coe_mk]
    rw [hfeq, steinbergFrob_zpow_apply, steinbergWDChar, weilNormChar]
    rcases fin2_eq i with rfl | rfl
    · simp [unramifiedChar]
    · simp only [Fin.val_one, one_ne_zero, ↓reduceIte, Matrix.cons_val_zero, pow_one,
        unramifiedChar, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_zpow_eq_zpow_val,
        Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val, mul_zpow, inv_zpow]
      have hpz : (p : K₀) ^ (Multiplicative.toAdd (deg w)) ≠ 0 := zpow_ne_zero _ hp0
      field_simp [hpz]
  map_monodromy := fun _ ↦ funext fun i ↦ by rcases fin2_eq i with rfl | rfl <;> rfl
/-- Local Euler polynomial of the Weil–Deligne representation of `steinbergHKModule`:
$P_p(X) = 1 - \alpha X$ for $I \le \ker(\deg)$ and $\deg(\mathrm{frob}) = 1$. -/
theorem saitoCarayol_localEulerPoly {p : ℕ} (hp0 : (p : K₀) ≠ 0)
    (deg : W →* Multiplicative ℤ) {K : Type*} [Field K] [Algebra K₀ K]
    {k : ℕ} (hk : 2 ≤ k) (α : K₀ˣ) (L : K) (I : Subgroup W) [I.Normal]
    (hI : I ≤ deg.ker) (frob : W) (hfrob : deg frob = Multiplicative.ofAdd 1) :
    (filteredPhiNToWD hp0 deg (steinbergHKModule p hp0 K k hk α L)).localEulerPoly I frob =
      1 - Polynomial.C (α : K₀) * Polynomial.X := by
  have hν : I ≤ (weilNormChar p hp0 deg).ker := le_ker_unramifiedChar _ hI
  have hχ : I ≤ (steinbergWDChar p hp0 deg α).ker := le_ker_unramifiedChar _ hI
  rw [(saitoCarayolWDIso hp0 deg hk α L).localEulerPoly_eq I frob,
    localEulerPoly_twistedSpecialRep_of_le (steinbergWDChar p hp0 deg α) 2 I hν hχ frob]
  congr 2; simp only [steinbergWDChar, weilNormChar, unramifiedChar, MonoidHom.coe_mk,
    OneHom.coe_mk, hfrob, toAdd_ofAdd, zpow_one, Units.val_mul, Units.val_mk0,
    Units.val_inv_eq_inv_val, PNat.val_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp [hp0]
/-- Local Artin conductor of the Weil–Deligne representation of `steinbergHKModule`:
equals $1$ for any ramification filtration on $I \le \ker(\deg)$. -/
theorem saitoCarayol_wdArtinConductor {p : ℕ} (hp0 : (p : K₀) ≠ 0)
    (deg : W →* Multiplicative ℤ) {K : Type*} [Field K] [Algebra K₀ K]
    {k : ℕ} (hk : 2 ≤ k) (α : K₀ˣ) (L : K) {I : Subgroup W}
    (F : RamificationFiltration I) (hI : I ≤ deg.ker) :
    (filteredPhiNToWD hp0 deg (steinbergHKModule p hp0 K k hk α L)).wdArtinConductor F = 1 := by
  have hν : I ≤ (weilNormChar p hp0 deg).ker := le_ker_unramifiedChar _ hI
  have hχ : I ≤ (steinbergWDChar p hp0 deg α).ker := le_ker_unramifiedChar _ hI
  rw [(saitoCarayolWDIso hp0 deg hk α L).wdArtinConductor_eq F,
    wdArtinConductor_twistedSpecialRep_of_le (steinbergWDChar p hp0 deg α) 2 F hν hχ]
  norm_num

end SaitoCarayolCompatibility

/-- **Deligne monodromy weight filtration of `steinbergMonodromy`**: $M_{-2} = \bot$,
$M_{-1} = M_0 = \ker N$, $M_1 = \top$, and graded dimensions $(1, 0, 1)$ at $(-1, 0, 1)$. -/
theorem saitoCarayol_monodromyFiltration (K₀ : Type*) [Field K₀] :
    monodromyFiltration (steinbergMonodromy K₀) (-2) = ⊥ ∧
      monodromyFiltration (steinbergMonodromy K₀) (-1) =
        LinearMap.ker (steinbergMonodromy K₀) ∧
      monodromyFiltration (steinbergMonodromy K₀) 0 = LinearMap.ker (steinbergMonodromy K₀) ∧
      monodromyFiltration (steinbergMonodromy K₀) 1 = ⊤ ∧
      Module.finrank K₀ (gradedPiece (monodromyFiltration (steinbergMonodromy K₀)) (-1)) = 1 ∧
      Module.finrank K₀ (gradedPiece (monodromyFiltration (steinbergMonodromy K₀)) 0) = 0 ∧
      Module.finrank K₀ (gradedPiece (monodromyFiltration (steinbergMonodromy K₀)) 1) = 1 := by
  set N := steinbergMonodromy K₀; have hN2 : N ^ 2 = 0 := steinbergMonodromy_sq
  have hM2 : monodromyFiltration N (-2) = ⊥ := monodromyFiltration_eq_bot N hN2 le_rfl
  have hM1 : monodromyFiltration N 1 = ⊤ := monodromyFiltration_eq_top N hN2 (by norm_num)
  have hker_le : LinearMap.ker N ≤ monodromyFiltration N (-1) := by
    rw [← range_steinbergMonodromy_eq_ker, ← Submodule.map_top, ← hM1]
    simpa only [show (1 : ℤ) - 2 = -1 by norm_num] using monodromyFiltration_map_le N 1
  have hM0_le : monodromyFiltration N 0 ≤ LinearMap.ker N := fun x hx ↦ by
    have h0 : N x ∈ monodromyFiltration N (-2) := monodromyFiltration_map_le N 0 ⟨x, hx, rfl⟩
    rw [hM2, Submodule.mem_bot] at h0; exact h0
  have hMm1 : monodromyFiltration N (-1) = LinearMap.ker N :=
    le_antisymm (le_trans (monodromyFiltration_mono N (by norm_num)) hM0_le) hker_le
  have hM0 : monodromyFiltration N 0 = LinearMap.ker N :=
    le_antisymm hM0_le (le_trans hker_le (monodromyFiltration_mono N (by norm_num)))
  have hgr_m1 : Module.finrank K₀ (gradedPiece (monodromyFiltration N) (-1)) = 1 := by
    have hbot : (monodromyFiltration N ((-1 : ℤ) - 1)).comap
        (monodromyFiltration N (-1)).subtype = ⊥ := by
      rw [show (-1 : ℤ) - 1 = -2 by norm_num, hM2, Submodule.comap_bot]
      exact LinearMap.ker_eq_bot.mpr Subtype.val_injective
    rw [(Submodule.quotEquivOfEqBot _ hbot).finrank_eq, hMm1]; exact finrank_ker_steinbergMonodromy
  have hgr_0 : Module.finrank K₀ (gradedPiece (monodromyFiltration N) 0) = 0 := by
    have htop : (monodromyFiltration N ((0 : ℤ) - 1)).comap (monodromyFiltration N 0).subtype =
        ⊤ := by
      rw [show (0 : ℤ) - 1 = -1 by norm_num, hMm1, hM0, eq_top_iff]; exact fun x _ ↦ x.2
    have : Subsingleton (gradedPiece (monodromyFiltration N) 0) :=
      ⟨fun a b ↦ Submodule.Quotient.induction_on _ a fun _ ↦
        Submodule.Quotient.induction_on _ b fun _ ↦
          (Submodule.Quotient.eq _).mpr (htop ▸ Submodule.mem_top)⟩
    exact Module.finrank_zero_of_subsingleton
  have hgr_1 : Module.finrank K₀ (gradedPiece (monodromyFiltration N) 1) = 1 := by
    set S1 := (monodromyFiltration N ((1 : ℤ) - 1)).comap (monodromyFiltration N 1).subtype
    have hadd := Submodule.finrank_quotient_add_finrank S1
    have heq : S1 ≃ₗ[K₀] LinearMap.ker N :=
      { toFun := fun x ↦ ⟨x.1.1, by simpa [S1, hM0] using x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, hM1 ▸ Submodule.mem_top⟩, by simp [S1, hM0]⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    rw [heq.finrank_eq, finrank_ker_steinbergMonodromy,
      show Module.finrank K₀ (monodromyFiltration N 1) = 2 by
        rw [hM1, finrank_top, Module.finrank_fin_fun]] at hadd
    exact Nat.add_right_cancel hadd
  exact ⟨hM2, hMm1, hM0, hM1, hgr_m1, hgr_0, hgr_1⟩

/-! ### 5. Ramified Quadratic $p$-Adic Field and Closed $0$-Binder Ground Realizations -/

section RamifiedPadicQuadField
variable (p : ℕ) [hp : Fact p.Prime]

private lemma padic_addVal_intCast_eq_zero {u : ℤ} (hu : ¬ ((p : ℤ) ∣ u)) :
    Padic.addValuation (p := p) (u : ℚ_[p]) = 0 := by
  have hu0 : (u : ℚ_[p]) ≠ 0 := fun h0 ↦ hu ((Int.cast_eq_zero.mp h0) ▸ dvd_zero _)
  rw [Padic.addValuation.apply hu0, Padic.valuation_intCast,
    padicValInt.eq_zero_of_not_dvd hu, Nat.cast_zero, WithTop.coe_zero]
/-- For $p \nmid u$, $u p \in \mathbb{Q}_p$ has valuation $1$ and is not a square. -/
theorem padic_not_isSquare_unit_mul_p {u : ℤ} (hu : ¬ ((p : ℤ) ∣ u)) :
    ¬ IsSquare ((u : ℚ_[p]) * (p : ℚ_[p])) := by
  rintro ⟨r, hr⟩
  have hv_rhs : Padic.addValuation (p := p) ((u : ℚ_[p]) * (p : ℚ_[p])) = (1 : ℤ) := by
    rw [AddValuation.map_mul, padic_addVal_intCast_eq_zero p hu,
      (AddValuation.isUnramifiedPadicValuation_padic p).1, zero_add]
  have hr0 : r ≠ 0 := fun h0 ↦ WithTop.top_ne_coe <| by
    rw [h0, mul_zero] at hr; rwa [hr, AddValuation.map_zero] at hv_rhs
  have hvr : Padic.addValuation (p := p) (r * r) =
      ((2 * (Padic.addValuation (p := p)).intVal r : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_mul, ← (Padic.addValuation (p := p)).coe_intVal_of_ne_zero hr0,
      ← WithTop.coe_add]; congr 1; ring
  rw [hr, hvr] at hv_rhs; have := WithTop.coe_injective hv_rhs; omega
/-- Ramified quadratic $p$-adic field $\mathbb{Q}_p(\sqrt{u p})$ ($p \nmid u$, $e = 2$). -/
@[ext] structure RamifiedPadicQuad (u : ℤ) (hu : ¬ ((p : ℤ) ∣ u)) : Type where
  /-- Underlying element of $\mathbb{Q}_p[\sqrt{u p}]$. -/
  val : QuadraticAlgebra ℚ_[p] ((u : ℚ_[p]) * (p : ℚ_[p])) 0
/-- Equivalence identifying `RamifiedPadicQuad p u hu` with its underlying `QuadraticAlgebra`. -/
@[expose] def RamifiedPadicQuad.equivQuad {u : ℤ} {hu : ¬ ((p : ℤ) ∣ u)} :
    RamifiedPadicQuad p u hu ≃ QuadraticAlgebra ℚ_[p] ((u : ℚ_[p]) * (p : ℚ_[p])) 0 :=
  ⟨RamifiedPadicQuad.val, RamifiedPadicQuad.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Field structure on `RamifiedPadicQuad p u hu`. -/
instance instFieldRamifiedPadicQuad {u : ℤ} {hu : ¬ ((p : ℤ) ∣ u)} :
    Field (RamifiedPadicQuad p u hu) :=
  let _ : Fact (¬ IsSquare ((u : ℚ_[p]) * (p : ℚ_[p]))) :=
    ⟨padic_not_isSquare_unit_mul_p p hu⟩
  (RamifiedPadicQuad.equivQuad p).field
private def RamifiedPadicQuad.ringEquivQuad {u : ℤ} (hu : ¬ ((p : ℤ) ∣ u)) :
    RamifiedPadicQuad p u hu ≃+* QuadraticAlgebra ℚ_[p] ((u : ℚ_[p]) * (p : ℚ_[p])) 0 :=
  { RamifiedPadicQuad.equivQuad p with map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
/-- Characteristic zero on `RamifiedPadicQuad p u hu`. -/
instance instCharZeroRamifiedPadicQuad {u : ℤ} {hu : ¬ ((p : ℤ) ∣ u)} :
    CharZero (RamifiedPadicQuad p u hu) where
  cast_injective m n h := by
    have hq := congr_arg (RamifiedPadicQuad.ringEquivQuad p hu) h
    rw [map_natCast, map_natCast] at hq
    have hre := congr_arg QuadraticAlgebra.re hq
    rw [QuadraticAlgebra.re_natCast, QuadraticAlgebra.re_natCast] at hre
    exact Nat.cast_injective hre
/-- Uniformizer $\varpi = \sqrt{u p} \in \mathbb{Q}_p(\sqrt{u p})$. -/
def ramifiedQuadPi {u : ℤ} (hu : ¬ ((p : ℤ) ∣ u)) : RamifiedPadicQuad p u hu :=
  ⟨QuadraticAlgebra.omega⟩
/-- Defining relation $\varpi^2 = u \cdot p$ in $\mathbb{Q}_p(\sqrt{u p})$. -/
theorem ramifiedQuadPi_sq {u : ℤ} (hu : ¬ ((p : ℤ) ∣ u)) :
    (ramifiedQuadPi p hu) ^ 2 =
      (u : RamifiedPadicQuad p u hu) * (p : RamifiedPadicQuad p u hu) := by
  apply (RamifiedPadicQuad.ringEquivQuad p hu).injective
  rw [map_pow, map_mul, map_intCast, map_natCast]
  change (QuadraticAlgebra.omega : QuadraticAlgebra ℚ_[p] _ 0) ^ 2 = _
  rw [QuadraticAlgebra.omega_pow_two_eq_add]
  ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
/-- Uniformizer $\varpi = \sqrt{u p}$ is nonzero. -/
theorem ramifiedQuadPi_ne_zero {u : ℤ} (hu : ¬ ((p : ℤ) ∣ u)) :
    ramifiedQuadPi p hu ≠ 0 := fun h0 ↦ by
  have h1 := congr_arg (fun z ↦ (RamifiedPadicQuad.ringEquivQuad p hu z).im) h0
  rw [map_zero] at h1; exact one_ne_zero h1
private lemma addVal_add_eq_min_of_ne {R : Type*} [Ring R] (v : AddValuation R (WithTop ℤ))
    {a b : R} (hne : v a ≠ v b) : v (a + b) = min (v a) (v b) := by
  refine le_antisymm ?_ (v.map_add a b)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [min_eq_left h.le]; by_contra hlt; push Not at hlt
    exact not_le_of_gt (lt_min hlt h) (by simpa [v.map_neg] using v.map_add (a + b) (-b))
  · rw [min_eq_right h.le]; by_contra hlt; push Not at hlt
    have hm := v.map_add (a + b) (-a); rw [show a + b + -a = b by abel, v.map_neg] at hm
    exact not_le_of_gt (lt_min hlt h) hm
private lemma padic_norm_addVal_eq_min {u : ℤ} (hu : ¬ ((p : ℤ) ∣ u))
    (z : QuadraticAlgebra ℚ_[p] ((u : ℚ_[p]) * (p : ℚ_[p])) 0) :
    Padic.addValuation (p := p) z.norm =
      min (Padic.addValuation (p := p) (z.re * z.re))
        (Padic.addValuation (p := p) (((u : ℚ_[p]) * (p : ℚ_[p])) * z.im * z.im)) := by
  rw [show z.norm = z.re * z.re + -(((u : ℚ_[p]) * (p : ℚ_[p])) * z.im * z.im) by
    simp [QuadraticAlgebra.norm_def, sub_eq_add_neg]]
  by_cases hre : z.re = 0
  · simp [hre]
  · by_cases him : z.im = 0
    · simp [him]
    · refine (addVal_add_eq_min_of_ne _ ?_).trans (by rw [AddValuation.map_neg])
      rw [AddValuation.map_neg, AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul,
        AddValuation.map_mul, padic_addVal_intCast_eq_zero p hu,
        (AddValuation.isUnramifiedPadicValuation_padic p).1, zero_add,
        ← (Padic.addValuation (p := p)).coe_intVal_of_ne_zero hre,
        ← (Padic.addValuation (p := p)).coe_intVal_of_ne_zero him,
        ← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add]
      intro heq; have := WithTop.coe_injective heq; omega
private lemma padic_addVal_sq_add_le (a b : ℚ_[p]) :
    min (Padic.addValuation (p := p) (a * a)) (Padic.addValuation (p := p) (b * b)) ≤
      Padic.addValuation (p := p) ((a + b) * (a + b)) := by
  rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul]
  have hmin := (Padic.addValuation (p := p)).map_add a b
  rcases le_total (Padic.addValuation (p := p) a) (Padic.addValuation (p := p) b) with hab | hba
  · rw [min_eq_left (add_le_add hab hab)]; rw [min_eq_left hab] at hmin; exact add_le_add hmin hmin
  · rw [min_eq_right (add_le_add hba hba)]; rw [min_eq_right hba] at hmin
    exact add_le_add hmin hmin
/-- Discrete additive valuation $v_E(z) = v_p(\mathrm{Norm}_{E / \mathbb{Q}_p}(z))$ on
$\mathbb{Q}_p(\sqrt{u p})$ ($e = 2$, $v_E(p) = 2$, $v_E(\varpi) = 1$). -/
def ramifiedQuadVal {u : ℤ} (hu : ¬ ((p : ℤ) ∣ u)) :
    AddValuation (RamifiedPadicQuad p u hu) (WithTop ℤ) :=
  AddValuation.of (fun z ↦ Padic.addValuation (p := p) z.val.norm)
    (by change Padic.addValuation (p := p) (RamifiedPadicQuad.ringEquivQuad p hu 0).norm = ⊤
        simp)
    (by change Padic.addValuation (p := p) (RamifiedPadicQuad.ringEquivQuad p hu 1).norm = 0
        simp)
    (fun x y ↦ by
      rw [show (x + y).val = x.val + y.val from rfl, padic_norm_addVal_eq_min p hu,
        padic_norm_addVal_eq_min p hu, padic_norm_addVal_eq_min p hu]
      set d : ℚ_[p] := (u : ℚ_[p]) * (p : ℚ_[p])
      have him : min (Padic.addValuation (p := p) (d * x.val.im * x.val.im))
          (Padic.addValuation (p := p) (d * y.val.im * y.val.im)) ≤
          Padic.addValuation (p := p) (d * (x.val + y.val).im * (x.val + y.val).im) := by
        rw [QuadraticAlgebra.im_add, mul_assoc d, mul_assoc d, mul_assoc d,
          (Padic.addValuation (p := p)).map_mul d, (Padic.addValuation (p := p)).map_mul d,
          (Padic.addValuation (p := p)).map_mul d]
        have hsq := padic_addVal_sq_add_le p x.val.im y.val.im
        rcases le_total (Padic.addValuation (p := p) (x.val.im * x.val.im))
            (Padic.addValuation (p := p) (y.val.im * y.val.im)) with hxy | hyx
        · rw [min_eq_left hxy] at hsq; exact le_trans (min_le_left _ _) (add_le_add le_rfl hsq)
        · rw [min_eq_right hyx] at hsq; exact le_trans (min_le_right _ _) (add_le_add le_rfl hsq)
      exact le_min
        (le_trans (min_le_min (min_le_left _ _) (min_le_left _ _))
          (padic_addVal_sq_add_le p x.val.re y.val.re))
        (le_trans (min_le_min (min_le_right _ _) (min_le_right _ _)) him))
    (fun x y ↦ by rw [show (x * y).val = x.val * y.val from rfl, map_mul, AddValuation.map_mul])
/-- Ramification index $e = 2$ for `ramifiedQuadVal`: $v_E(p) = 2$. -/
theorem ramifiedQuadVal_p {u : ℤ} (hu : ¬ ((p : ℤ) ∣ u)) :
    ramifiedQuadVal p hu (p : RamifiedPadicQuad p u hu) = ((2 : ℕ) : ℤ) := by
  change Padic.addValuation (p := p) (RamifiedPadicQuad.ringEquivQuad p hu (p : _)).norm = _
  rw [map_natCast, QuadraticAlgebra.norm_natCast, sq, AddValuation.map_mul,
    (AddValuation.isUnramifiedPadicValuation_padic p).1, ← WithTop.coe_add]; rfl
/-- Uniformizer valuation in $\mathbb{Q}_p(\sqrt{u p})$: $v_E(\varpi) = 1$. -/
theorem ramifiedQuadVal_pi {u : ℤ} (hu : ¬ ((p : ℤ) ∣ u)) :
    ramifiedQuadVal p hu (ramifiedQuadPi p hu) = (1 : ℤ) := by
  let ωq : QuadraticAlgebra ℚ_[p] ((u : ℚ_[p]) * (p : ℚ_[p])) 0 := QuadraticAlgebra.omega
  change Padic.addValuation (p := p) ωq.norm = (1 : ℤ)
  have hnorm : ωq.norm = -((u : ℚ_[p]) * (p : ℚ_[p])) := by
    simp [ωq, QuadraticAlgebra.norm_def]
  rw [hnorm, AddValuation.map_neg, AddValuation.map_mul, padic_addVal_intCast_eq_zero p hu,
    (AddValuation.isUnramifiedPadicValuation_padic p).1, zero_add]

end RamifiedPadicQuadField

section GroundRealizations

private lemma zmod4_unit_eq (u : (ZMod 4)ˣ) : u = 1 ∨ u = -1 := by
  rcases (by revert u; decide : u.1 = 1 ∨ u.1 = 3) with h | h
  · exact Or.inl (Units.ext h)
  · exact Or.inr (Units.ext (by rw [h]; decide))
/-- Primitive odd quadratic Dirichlet character $\chi_{-4}$ modulo $4$ ($1 \mapsto 1$,
$3 \mapsto -1$). -/
def chiModFour (K₀ : Type*) [Field K₀] : DirichletCharacter K₀ 4 :=
  MulChar.ofUnitHom
    { toFun := fun u ↦ if u = 1 then 1 else -1, map_one' := by simp
      map_mul' := fun a b ↦ by
        rcases zmod4_unit_eq a with rfl | rfl <;> rcases zmod4_unit_eq b with rfl | rfl <;>
          simp [show (-1 : (ZMod 4)ˣ) ≠ 1 by decide] }
/-- Evaluation of $\chi_{-4}$ at $3 \pmod 4$: $\chi_{-4}(3) = -1$. -/
theorem chiModFour_three (K₀ : Type*) [Field K₀] : chiModFour K₀ (3 : ZMod 4) = -1 := by
  have hu : IsUnit (3 : ZMod 4) := by decide
  rw [← hu.unit_spec, chiModFour, MulChar.ofUnitHom_coe]
  have hne : hu.unit ≠ 1 := fun h ↦ absurd (hu.unit_spec ▸ congr_arg Units.val h) (by decide)
  simp [hne]
/-- In characteristic zero, $\chi_{-4}$ has exact conductor $4$ (hence is primitive). -/
theorem chiModFour_conductor (K₀ : Type*) [Field K₀] [CharZero K₀] :
    (chiModFour K₀).conductor = 4 := by
  have hpos := Nat.pos_of_ne_zero (chiModFour K₀).conductor_ne_zero
  have hc : (chiModFour K₀).conductor = 1 ∨ (chiModFour K₀).conductor = 2 ∨
      (chiModFour K₀).conductor = 4 := by
    rcases (chiModFour K₀).conductor_dvd_level with ⟨q, hq⟩
    match q, hq with
    | 0, h => simp at h
    | 1, h | 2, h | 3, h | 4, h => omega
    | n + 5, h => nlinarith
  have hne : (chiModFour K₀ (3 : ZMod 4)) ≠ 1 := fun h3 ↦ by
    rw [chiModFour_three] at h3
    exact absurd (Nat.cast_eq_zero.mp (show (2 : K₀) = 0 by linear_combination -h3)) (by decide)
  rcases hc with h1 | h2 | h4
  · exact (hne (((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr h1) ▸
      MulChar.one_apply (by decide : IsUnit (3 : ZMod 4)))).elim
  · have hker := (DirichletCharacter.factorsThrough_iff_ker_unitsMap (by norm_num : 2 ∣ 4)).mp
      (h2 ▸ (chiModFour K₀).factorsThrough_conductor)
    have hu : IsUnit (3 : ZMod 4) := by decide
    have hmem : hu.unit ∈ (ZMod.unitsMap (by norm_num : 2 ∣ 4)).ker := by
      rw [MonoidHom.mem_ker]; ext
      change ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) (hu.unit : ZMod 4) = 1
      rw [hu.unit_spec]; decide
    have h1 := congr_arg Units.val (hker hmem)
    rw [MulChar.coe_toUnitHom, hu.unit_spec, Units.val_one] at h1; exact (hne h1).elim
  · exact h4
/-- Induced Dirichlet character modulo $N$ lifting $\chi_{-4}$ along $4 \mid N$. -/
def chiModFourLevel (K₀ : Type*) [Field K₀] {N : ℕ} (h4 : 4 ∣ N) :
    DirichletCharacter K₀ N := DirichletCharacter.changeLevel h4 (chiModFour K₀)
private lemma primitiveCharacter_chiModFourLevel (K₀ : Type*) [Field K₀]
    {N : ℕ} [NeZero N] (h4 : 4 ∣ N) {a : ℤ} (ha : IsCoprime a 4) :
    (chiModFourLevel K₀ h4).primitiveCharacter (a : ZMod (chiModFourLevel K₀ h4).conductor) =
      chiModFour K₀ (a : ZMod 4) :=
  (DirichletCharacter.primitiveCharacter_changeLevel_apply h4 (chiModFour K₀) a).trans
    (DirichletCharacter.primitiveCharacter_apply_of_isCoprime (chiModFour K₀) ha)
/-- Local `Fact (Nat.Prime 5)` scoped inside `GroundRealizations` for $p = 5$ witnesses. -/
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
private lemma mult_mul_not_dvd {p m : ℕ} [Fact p.Prime] (hm0 : m ≠ 0) (hdvd : ¬ p ∣ m) :
    multiplicity p (p * m) = 1 := by
  rw [Nat.multiplicity_mul (Fact.out : p.Prime).ne_zero hm0, Nat.Prime.multiplicity_self (p := p),
    multiplicity_eq_zero_of_not_dvd hdvd]
private lemma ground_wt4_hAL {p N : ℕ} [Fact p.Prime] [NeZero N] (α : ℚ_[p]ˣ)
    (hα : (α : ℚ_[p]) = -(p : ℚ_[p])) :
    let χ : DirichletCharacter ℚ_[p] N := 1
    ¬ (p ∣ χ.conductor) ∧ (α : ℚ_[p]) ^ 2 =
      χ.primitiveCharacter (p : ZMod χ.conductor) * (p : ℚ_[p]) ^ (4 - 2) := by
  refine ⟨by rw [DirichletCharacter.conductor_one]; exact (Fact.out : p.Prime).not_dvd_one, ?_⟩
  have hprim : (1 : DirichletCharacter ℚ_[p] N).primitiveCharacter
      (p : ZMod (1 : DirichletCharacter ℚ_[p] N).conductor) = 1 := by
    rw [DirichletCharacter.primitiveCharacter_one]
    exact MulChar.one_apply (by
      rw [DirichletCharacter.conductor_one]; exact isUnit_of_subsingleton _)
  rw [hprim, one_mul, hα]; ring
private lemma ground_tail {K₀ : Type*} [Field K₀] {p N k e : ℕ} [NeZero N] (hp : p.Prime)
    (hp0 : (p : K₀) ≠ 0) (hk3 : 3 ≤ k) (χ : DirichletCharacter K₀ N)
    (hc : ¬ p ∣ χ.conductor) (α : K₀ˣ) (L : K₀) {v : AddValuation K₀ (WithTop ℤ)}
    (he : 0 < e) (hv : v (p : K₀) = (e : ℤ))
    (hAL : (α : K₀) ^ 2 = χ.primitiveCharacter (p : ZMod χ.conductor) * (p : K₀) ^ (k - 2)) :
    let deg := MonoidHom.id (Multiplicative ℤ)
    let M := steinbergHKModule p hp0 K₀ k (by omega) α L
    IsWeaklyAdmissibleOfRamIndex M v e ∧
      (∀ (D' : Submodule K₀ (Fin 2 → K₀)) (hD' : M.IsPhiNStable D'),
        D' ≠ ⊥ → D' ≠ ⊤ → (e : ℤ) * (M.subobject D' hD').hodgeEndpoint <
          (M.subobject D' hD').newtonEndpoint v) ∧
      (M.monodromy ≠ 0 ∧ Nonempty (WDIso (filteredPhiNToWD hp0 deg M)
        (twistedSpecialRep K₀ (weilNormChar p hp0 deg) (steinbergWDChar p hp0 deg α) 2))) ∧
      ((filteredPhiNToWD hp0 deg M).localEulerPoly ⊥ (Multiplicative.ofAdd 1) =
          1 - Polynomial.C (α : K₀) * Polynomial.X ∧
        (filteredPhiNToWD hp0 deg M).wdArtinConductor (RamificationFiltration.tame ⊥) = 1) :=
  let hsl := intVal_of_atkinLehner_steinberg hp hp0 (by omega) χ hc α hv hAL
  ⟨isWeaklyAdmissibleOfRamIndex_steinbergHKModule_of_newform hp hp0 (by omega) χ hc α L
      he hv hAL,
   fun _ hD' h1 h2 ↦ higherWeight_strict_admissible hp0 hk3 α L he hsl hD' h1 h2,
   ⟨steinbergHKModule_monodromy_ne_zero p hp0 k (by omega) α L,
    ⟨saitoCarayolWDIso hp0 (MonoidHom.id _) (by omega) α L⟩⟩,
   ⟨saitoCarayol_localEulerPoly hp0 (MonoidHom.id _) (by omega) α L ⊥ bot_le
      (Multiplicative.ofAdd 1) rfl,
    saitoCarayol_wdArtinConductor hp0 (MonoidHom.id _) (by omega) α L
      (RamificationFiltration.tame ⊥) bot_le⟩⟩

private lemma ground_wt3_hAL {p N : ℕ} [Fact p.Prime] [NeZero N] {u : ℤ}
    (hu : ¬ ((p : ℤ) ∣ u)) (h4 : 4 ∣ N) (hp4 : Nat.Coprime p 4)
    (hchi : chiModFour (RamifiedPadicQuad p u hu) (((p : ℕ) : ℤ) : ZMod 4) =
      (u : RamifiedPadicQuad p u hu)) :
    let E := RamifiedPadicQuad p u hu
    let α : Eˣ := Units.mk0 (ramifiedQuadPi p hu) (ramifiedQuadPi_ne_zero p hu)
    let χ : DirichletCharacter E N := chiModFourLevel E h4
    ¬ (p ∣ χ.conductor) ∧ (α : E) ^ 2 =
      χ.primitiveCharacter (p : ZMod χ.conductor) * (p : E) ^ (3 - 2) := by
  intro E α χ
  refine ⟨by
    dsimp only [χ, chiModFourLevel]; rw [DirichletCharacter.conductor_changeLevel,
      chiModFour_conductor]
    exact fun hd ↦ (Fact.out : p.Prime).ne_one (Nat.eq_one_of_dvd_coprimes hp4 dvd_rfl hd), ?_⟩
  have hcop : IsCoprime (p : ℤ) 4 := by exact_mod_cast hp4.isCoprime
  have hpz : (p : ZMod χ.conductor) = (((p : ℕ) : ℤ) : ZMod χ.conductor) :=
    (Int.cast_natCast p).symm
  dsimp only [α, χ] at hpz ⊢
  rw [hpz, primitiveCharacter_chiModFourLevel E h4 hcop, hchi, Units.val_mk0,
    ramifiedQuadPi_sq p hu, pow_one]

/-- **Closed $0$-binder ground realization at $p = 3, k = 4$** ($N = 6$, $\chi = 1$,
$\alpha = -3$, $\mathcal{L} = 1$). -/
theorem steinbergHK_weight4_prime3 :
    let deg := MonoidHom.id (Multiplicative ℤ); let hp0 : (3 : ℚ_[3]) ≠ 0 := by norm_num
    let α : ℚ_[3]ˣ := Units.mk0 (-3 : ℚ_[3]) (by norm_num)
    let χ : DirichletCharacter ℚ_[3] 6 := 1
    let M := steinbergHKModule 3 hp0 ℚ_[3] 4 (by omega) α (1 : ℚ_[3])
    multiplicity 3 6 = 1 ∧ ¬ (3 ∣ χ.conductor) ∧
      (α : ℚ_[3]) ^ 2 =
        χ.primitiveCharacter (3 : ZMod χ.conductor) * (3 : ℚ_[3]) ^ (4 - 2) ∧
      M.IsWeaklyAdmissible (Padic.addValuation (p := 3)) ∧
      (∀ (D' : Submodule ℚ_[3] (Fin 2 → ℚ_[3])) (hD' : M.IsPhiNStable D'),
        D' ≠ ⊥ → D' ≠ ⊤ → (M.subobject D' hD').hodgeEndpoint <
          (M.subobject D' hD').newtonEndpoint (Padic.addValuation (p := 3))) ∧
      (M.monodromy ≠ 0 ∧ Nonempty (WDIso (filteredPhiNToWD hp0 deg M)
        (twistedSpecialRep ℚ_[3] (weilNormChar 3 hp0 deg) (steinbergWDChar 3 hp0 deg α) 2))) ∧
      ((filteredPhiNToWD hp0 deg M).localEulerPoly ⊥ (Multiplicative.ofAdd 1) =
          1 - Polynomial.C (-3 : ℚ_[3]) * Polynomial.X ∧
        (filteredPhiNToWD hp0 deg M).wdArtinConductor (RamificationFiltration.tame ⊥) = 1) := by
  intro deg hp0 α χ M; obtain ⟨hc, hAL⟩ := ground_wt4_hAL (N := 6) α rfl
  obtain ⟨ha, hs, hw1, hw2⟩ := ground_tail Nat.prime_three hp0 (by omega : 3 ≤ 4) χ hc α 1
    Nat.zero_lt_one (AddValuation.isUnramifiedPadicValuation_padic 3).1 hAL
  exact ⟨mult_mul_not_dvd (p := 3) (m := 2) (by norm_num) (by decide), hc, hAL,
    (isWeaklyAdmissibleOfRamIndex_one_iff M _).mp ha,
    fun D' hD' h1 h2 ↦ by simpa using hs D' hD' h1 h2, hw1, hw2⟩

/-- **Closed $0$-binder ground realization at $p = 5, k = 4$** ($N = 5$, $\chi = 1$,
$\alpha = -5$, $\mathcal{L} = 2$). -/
theorem steinbergHK_weight4_prime5 :
    let deg := MonoidHom.id (Multiplicative ℤ); let hp0 : (5 : ℚ_[5]) ≠ 0 := by norm_num
    let α : ℚ_[5]ˣ := Units.mk0 (-5 : ℚ_[5]) (by norm_num)
    let χ : DirichletCharacter ℚ_[5] 5 := 1
    let M := steinbergHKModule 5 hp0 ℚ_[5] 4 (by omega) α (2 : ℚ_[5])
    multiplicity 5 5 = 1 ∧ ¬ (5 ∣ χ.conductor) ∧
      (α : ℚ_[5]) ^ 2 =
        χ.primitiveCharacter (5 : ZMod χ.conductor) * (5 : ℚ_[5]) ^ (4 - 2) ∧
      M.IsWeaklyAdmissible (Padic.addValuation (p := 5)) ∧
      (∀ (D' : Submodule ℚ_[5] (Fin 2 → ℚ_[5])) (hD' : M.IsPhiNStable D'),
        D' ≠ ⊥ → D' ≠ ⊤ → (M.subobject D' hD').hodgeEndpoint <
          (M.subobject D' hD').newtonEndpoint (Padic.addValuation (p := 5))) ∧
      (M.monodromy ≠ 0 ∧ Nonempty (WDIso (filteredPhiNToWD hp0 deg M)
        (twistedSpecialRep ℚ_[5] (weilNormChar 5 hp0 deg) (steinbergWDChar 5 hp0 deg α) 2))) ∧
      ((filteredPhiNToWD hp0 deg M).localEulerPoly ⊥ (Multiplicative.ofAdd 1) =
          1 - Polynomial.C (-5 : ℚ_[5]) * Polynomial.X ∧
        (filteredPhiNToWD hp0 deg M).wdArtinConductor (RamificationFiltration.tame ⊥) = 1) := by
  intro deg hp0 α χ M; obtain ⟨hc, hAL⟩ := ground_wt4_hAL (N := 5) α rfl
  obtain ⟨ha, hs, hw1, hw2⟩ := ground_tail Nat.prime_five hp0 (by omega : 3 ≤ 4) χ hc α 2
    Nat.zero_lt_one (AddValuation.isUnramifiedPadicValuation_padic 5).1 hAL
  exact ⟨Nat.Prime.multiplicity_self (p := 5), hc, hAL,
    (isWeaklyAdmissibleOfRamIndex_one_iff M _).mp ha,
    fun D' hD' h1 h2 ↦ by simpa using hs D' hD' h1 h2, hw1, hw2⟩

/-- **Closed $0$-binder ground realization at $p = 3, k = 3$** ($N = 12$, $\chi = \chi_{-4}$,
$E = \mathbb{Q}_3(\sqrt{-3})$ of index $e = 2$, $\alpha = \sqrt{-3}$, $\mathcal{L} = 1$). -/
theorem steinbergHK_weight3_prime3 :
    let deg := MonoidHom.id (Multiplicative ℤ)
    let hu : ¬ ((3 : ℤ) ∣ (-1 : ℤ)) := by decide
    let E := RamifiedPadicQuad 3 (-1) hu; let hp0 : (3 : E) ≠ 0 := by norm_num
    let α : Eˣ := Units.mk0 (ramifiedQuadPi 3 hu) (ramifiedQuadPi_ne_zero 3 hu)
    let χ : DirichletCharacter E 12 := chiModFourLevel E (by norm_num : 4 ∣ 12)
    let vE := ramifiedQuadVal 3 hu; let M := steinbergHKModule 3 hp0 E 3 (by omega) α (1 : E)
    multiplicity 3 12 = 1 ∧ ¬ (3 ∣ χ.conductor) ∧
      (α : E) ^ 2 = χ.primitiveCharacter (3 : ZMod χ.conductor) * (3 : E) ^ (3 - 2) ∧
      IsWeaklyAdmissibleOfRamIndex M vE 2 ∧
      (∀ (D' : Submodule E (Fin 2 → E)) (hD' : M.IsPhiNStable D'), D' ≠ ⊥ → D' ≠ ⊤ →
        (2 : ℤ) * (M.subobject D' hD').hodgeEndpoint < (M.subobject D' hD').newtonEndpoint vE) ∧
      (M.monodromy ≠ 0 ∧ Nonempty (WDIso (filteredPhiNToWD hp0 deg M)
        (twistedSpecialRep E (weilNormChar 3 hp0 deg) (steinbergWDChar 3 hp0 deg α) 2))) ∧
      ((filteredPhiNToWD hp0 deg M).localEulerPoly ⊥ (Multiplicative.ofAdd 1) =
          1 - Polynomial.C (α : E) * Polynomial.X ∧
        (filteredPhiNToWD hp0 deg M).wdArtinConductor (RamificationFiltration.tame ⊥) = 1) := by
  intro deg hu E hp0 α χ vE M
  obtain ⟨hc, hAL⟩ := ground_wt3_hAL (p := 3) (N := 12) hu (by norm_num) (by decide)
    (by rw [show (((3 : ℕ) : ℤ) : ZMod 4) = 3 by decide, chiModFour_three]; norm_num)
  exact ⟨mult_mul_not_dvd (p := 3) (m := 4) (by norm_num) (by decide), hc, hAL,
    ground_tail Nat.prime_three hp0 le_rfl χ hc α 1 (by norm_num) (ramifiedQuadVal_p 3 hu) hAL⟩

/-- **Closed $0$-binder ground realization at $p = 5, k = 3$** ($N = 20$, $\chi = \chi_{-4}$,
$E = \mathbb{Q}_5(\sqrt{5})$ of index $e = 2$, $\alpha = \sqrt{5}$, $\mathcal{L} = 2$). -/
theorem steinbergHK_weight3_prime5 :
    let deg := MonoidHom.id (Multiplicative ℤ); let hu : ¬ ((5 : ℤ) ∣ (1 : ℤ)) := by decide
    let E := RamifiedPadicQuad 5 1 hu; let hp0 : (5 : E) ≠ 0 := by norm_num
    let α : Eˣ := Units.mk0 (ramifiedQuadPi 5 hu) (ramifiedQuadPi_ne_zero 5 hu)
    let χ : DirichletCharacter E 20 := chiModFourLevel E (by norm_num : 4 ∣ 20)
    let vE := ramifiedQuadVal 5 hu; let M := steinbergHKModule 5 hp0 E 3 (by omega) α (2 : E)
    multiplicity 5 20 = 1 ∧ ¬ (5 ∣ χ.conductor) ∧
      (α : E) ^ 2 = χ.primitiveCharacter (5 : ZMod χ.conductor) * (5 : E) ^ (3 - 2) ∧
      IsWeaklyAdmissibleOfRamIndex M vE 2 ∧
      (∀ (D' : Submodule E (Fin 2 → E)) (hD' : M.IsPhiNStable D'), D' ≠ ⊥ → D' ≠ ⊤ →
        (2 : ℤ) * (M.subobject D' hD').hodgeEndpoint < (M.subobject D' hD').newtonEndpoint vE) ∧
      (M.monodromy ≠ 0 ∧ Nonempty (WDIso (filteredPhiNToWD hp0 deg M)
        (twistedSpecialRep E (weilNormChar 5 hp0 deg) (steinbergWDChar 5 hp0 deg α) 2))) ∧
      ((filteredPhiNToWD hp0 deg M).localEulerPoly ⊥ (Multiplicative.ofAdd 1) =
          1 - Polynomial.C (α : E) * Polynomial.X ∧
        (filteredPhiNToWD hp0 deg M).wdArtinConductor (RamificationFiltration.tame ⊥) = 1) := by
  intro deg hu E hp0 α χ vE M
  obtain ⟨hc, hAL⟩ := ground_wt3_hAL (p := 5) (N := 20) hu (by norm_num) (by decide)
    (by rw [show (((5 : ℕ) : ℤ) : ZMod 4) = 1 by decide, map_one]; norm_num)
  exact ⟨mult_mul_not_dvd (p := 5) (m := 4) (by norm_num) (by decide), hc, hAL,
    ground_tail Nat.prime_five hp0 le_rfl χ hc α 2 (by norm_num) (ramifiedQuadVal_p 5 hu) hAL⟩

end GroundRealizations

end PaperLib.NumberTheory.EulerSystems.Kato.BadPrimeCurves
