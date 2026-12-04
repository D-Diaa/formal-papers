module

public import PaperLib.NumericalAnalysis.FiniteElement.MimeticHistopolant.Basic

/-!
# Tensor-Product 3D Mimetic Spectral Element De Rham Complex

Algebraic discrete de Rham complex on a 3D tensor-product spectral element of anisotropic
polynomial degrees $(p_x, p_y, p_z)$: discrete 0-form (nodal), 1-form (edge), 2-form (face), and
3-form (volume) coefficient spaces, topological coboundary incidence operators
$\mathbf{E}^{(1,0)}$ (gradient), $\mathbf{E}^{(2,1)}$ (curl), and $\mathbf{E}^{(3,2)}$
(divergence), exact cochain complex identities $\mathbf{E}^{(2,1)} \mathbf{E}^{(1,0)} = 0$ and
$\mathbf{E}^{(3,2)} \mathbf{E}^{(2,1)} = 0$, exactness of the tensor-product complex on a single
reference brick (trivial cohomology $H^0 = \mathbb{R}$, $H^1 = 0$, $H^2 = 0$, $H^3 = 0$),
horizontal–vertical $(2 + 1)$ block decompositions of $\mathbf{E}^{(1,0)}$, $\mathbf{E}^{(2,1)}$,
and $\mathbf{E}^{(3,2)}$ (including exact vanishing of the $(\perp, \perp)$ curl block), and
concrete non-vacuity separation witnesses.

## Main declarations

- `FiniteElement.TensorNodeIdx`, `FiniteElement.TensorEdgeIdx`, `FiniteElement.TensorFaceIdx`,
  `FiniteElement.TensorCellIdx`: index types for 0-, 1-, 2-, and 3-form degrees of freedom on an
  anisotropic $(p_x, p_y, p_z)$ reference spectral element.
- `FiniteElement.tensorGrad`, `FiniteElement.tensorCurl`, `FiniteElement.tensorDiv`:
  discrete gradient, curl, and divergence incidence operators acting on tensor-product cochains.
- `FiniteElement.tensorGradHoriz`, `FiniteElement.tensorGradVert`,
  `FiniteElement.tensorGrad_eq_horiz_add_vert`,
  `FiniteElement.tensorCurlHorizHoriz`, `FiniteElement.tensorCurlHorizVert`,
  `FiniteElement.tensorCurlVertHoriz`, `FiniteElement.tensorCurl_eq_blocks`,
  `FiniteElement.tensorCurl_vert_snd_snd_eq_zero`,
  `FiniteElement.tensorDivHoriz`, `FiniteElement.tensorDivVert`,
  `FiniteElement.tensorDiv_eq_horiz_add_vert`:
  horizontal–vertical $(2 + 1)$ block decompositions of discrete gradient, curl, and divergence.
- `FiniteElement.tensorCurl_tensorGrad`, `FiniteElement.tensorDiv_tensorCurl`:
  exact discrete de Rham cochain identities $\nabla_h \times (\nabla_h \alpha) = 0$ and
  $\nabla_h \cdot (\nabla_h \times \beta) = 0$.
- `FiniteElement.tensorGrad_eq_zero_iff`, `FiniteElement.tensorDiv_surjective`,
  `FiniteElement.tensorCurl_exact`, `FiniteElement.tensorDiv_exact`:
  full discrete Poincaré exactness on the 3D tensor-product reference element for arbitrary
  anisotropic degrees $(p_x, p_y, p_z)$.
- `FiniteElement.exists_tensorCurl_ne_zero`, `FiniteElement.exists_tensorDiv_ne_zero`:
  nontrivial separation witnesses for discrete curl and divergence on `px = py = pz = 1`.
-/

@[expose] public section

open scoped BigOperators

namespace FiniteElement

/-! ### 3D Tensor-Product Degree-of-Freedom Index Types -/

/-- 0-form (nodal) index on an anisotropic `(px, py, pz)` element:
`Fin (px + 1) × Fin (py + 1) × Fin (pz + 1)`. -/
abbrev TensorNodeIdx (px py pz : ℕ) : Type :=
  Fin (px + 1) × Fin (py + 1) × Fin (pz + 1)

/-- 1-form (edge) index split into x-edges, y-edges, and z-edges:
`(Fin px × Fin (py + 1) × Fin (pz + 1)) ⊕ (Fin (px + 1) × Fin py × Fin (pz + 1)) ⊕
 (Fin (px + 1) × Fin (py + 1) × Fin pz)`. -/
abbrev TensorEdgeIdx (px py pz : ℕ) : Type :=
  (Fin px × Fin (py + 1) × Fin (pz + 1)) ⊕
  (Fin (px + 1) × Fin py × Fin (pz + 1)) ⊕
  (Fin (px + 1) × Fin (py + 1) × Fin pz)

/-- 2-form (face) index split into x-normal faces (`dy ∧ dz`), y-normal faces (`dz ∧ dx`), and
z-normal faces (`dx ∧ dy`):
`(Fin (px + 1) × Fin py × Fin pz) ⊕ (Fin px × Fin (py + 1) × Fin pz) ⊕
 (Fin px × Fin py × Fin (pz + 1))`. -/
abbrev TensorFaceIdx (px py pz : ℕ) : Type :=
  (Fin (px + 1) × Fin py × Fin pz) ⊕
  (Fin px × Fin (py + 1) × Fin pz) ⊕
  (Fin px × Fin py × Fin (pz + 1))

/-- 3-form (volume cell) index: `Fin px × Fin py × Fin pz`. -/
abbrev TensorCellIdx (px py pz : ℕ) : Type :=
  Fin px × Fin py × Fin pz

/-- Discrete 0-form (nodal) cochain space `ℝ^{(px+1)(py+1)(pz+1)}`. -/
abbrev Cochain0 (px py pz : ℕ) : Type := TensorNodeIdx px py pz → ℝ

/-- Discrete 1-form (edge) cochain space represented as `(e_x, e_y, e_z)`. -/
abbrev Cochain1 (px py pz : ℕ) : Type :=
  (Fin px × Fin (py + 1) × Fin (pz + 1) → ℝ) ×
  (Fin (px + 1) × Fin py × Fin (pz + 1) → ℝ) ×
  (Fin (px + 1) × Fin (py + 1) × Fin pz → ℝ)

/-- Discrete 2-form (face) cochain space represented as `(f_x, f_y, f_z)`. -/
abbrev Cochain2 (px py pz : ℕ) : Type :=
  (Fin (px + 1) × Fin py × Fin pz → ℝ) ×
  (Fin px × Fin (py + 1) × Fin pz → ℝ) ×
  (Fin px × Fin py × Fin (pz + 1) → ℝ)

/-- Discrete 3-form (volume) cochain space `ℝ^{px · py · pz}`. -/
abbrev Cochain3 (px py pz : ℕ) : Type := TensorCellIdx px py pz → ℝ

/-! ### Discrete Gradient, Curl, and Divergence Coboundary Operators & (2+1) Block Splits -/

/-- Discrete 3D tensor-product gradient `E^{(1,0)} : Cochain0 → Cochain1`. -/
def tensorGrad {px py pz : ℕ} (φ : Cochain0 px py pz) : Cochain1 px py pz :=
  (fun (i, j, k) ↦ φ (i.succ, j, k) - φ (i.castSucc, j, k),
   fun (i, j, k) ↦ φ (i, j.succ, k) - φ (i, j.castSucc, k),
   fun (i, j, k) ↦ φ (i, j, k.succ) - φ (i, j, k.castSucc))

/-- Definitional unfolding lemma for `tensorGrad`. -/
lemma tensorGrad_def {px py pz : ℕ} (φ : Cochain0 px py pz) :
    tensorGrad φ =
      (fun (i, j, k) ↦ φ (i.succ, j, k) - φ (i.castSucc, j, k),
       fun (i, j, k) ↦ φ (i, j.succ, k) - φ (i, j.castSucc, k),
       fun (i, j, k) ↦ φ (i, j, k.succ) - φ (i, j, k.castSucc)) := rfl

/-- Componentwise x-edge evaluation of `tensorGrad`. -/
@[simp, grind =] lemma tensorGrad_fst_apply {px py pz : ℕ} (φ : Cochain0 px py pz)
    (i : Fin px) (j : Fin (py + 1)) (k : Fin (pz + 1)) :
    (tensorGrad φ).1 (i, j, k) = φ (i.succ, j, k) - φ (i.castSucc, j, k) := rfl

/-- Componentwise y-edge evaluation of `tensorGrad`. -/
@[simp, grind =] lemma tensorGrad_snd_fst_apply {px py pz : ℕ} (φ : Cochain0 px py pz)
    (i : Fin (px + 1)) (j : Fin py) (k : Fin (pz + 1)) :
    (tensorGrad φ).2.1 (i, j, k) = φ (i, j.succ, k) - φ (i, j.castSucc, k) := rfl

/-- Componentwise z-edge evaluation of `tensorGrad`. -/
@[simp, grind =] lemma tensorGrad_snd_snd_apply {px py pz : ℕ} (φ : Cochain0 px py pz)
    (i : Fin (px + 1)) (j : Fin (py + 1)) (k : Fin pz) :
    (tensorGrad φ).2.2 (i, j, k) = φ (i, j, k.succ) - φ (i, j, k.castSucc) := rfl

/-- Horizontal block `E^{(1,0)}_∥ : Cochain0 → Cochain1` of the discrete gradient. -/
def tensorGradHoriz {px py pz : ℕ} (φ : Cochain0 px py pz) : Cochain1 px py pz :=
  ((tensorGrad φ).1, (tensorGrad φ).2.1, 0)

/-- Definitional unfolding lemma for `tensorGradHoriz`. -/
lemma tensorGradHoriz_def {px py pz : ℕ} (φ : Cochain0 px py pz) :
    tensorGradHoriz φ = ((tensorGrad φ).1, (tensorGrad φ).2.1, 0) := rfl

/-- Vertical block `E^{(1,0)}_⊥ : Cochain0 → Cochain1` of the discrete gradient. -/
def tensorGradVert {px py pz : ℕ} (φ : Cochain0 px py pz) : Cochain1 px py pz :=
  (0, 0, (tensorGrad φ).2.2)

/-- Definitional unfolding lemma for `tensorGradVert`. -/
lemma tensorGradVert_def {px py pz : ℕ} (φ : Cochain0 px py pz) :
    tensorGradVert φ = (0, 0, (tensorGrad φ).2.2) := rfl

/-- Exact horizontal–vertical (2+1) splitting of discrete gradient:
`E^{(1,0)} φ = E^{(1,0)}_∥ φ + E^{(1,0)}_⊥ φ`. -/
theorem tensorGrad_eq_horiz_add_vert {px py pz : ℕ} (φ : Cochain0 px py pz) :
    tensorGrad φ = tensorGradHoriz φ + tensorGradVert φ := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext ⟨i, j, k⟩ <;>
    simp [tensorGradHoriz_def, tensorGradVert_def]

/-- Discrete 3D tensor-product curl `E^{(2,1)} : Cochain1 → Cochain2`:
`(∂_y e_z - ∂_z e_y, ∂_z e_x - ∂_x e_z, ∂_x e_y - ∂_y e_x)`. -/
def tensorCurl {px py pz : ℕ} (e : Cochain1 px py pz) : Cochain2 px py pz :=
  let (ex, ey, ez) := e
  (fun (i, j, k) ↦ (ez (i, j.succ, k) - ez (i, j.castSucc, k)) -
                   (ey (i, j, k.succ) - ey (i, j, k.castSucc)),
   fun (i, j, k) ↦ (ex (i, j, k.succ) - ex (i, j, k.castSucc)) -
                   (ez (i.succ, j, k) - ez (i.castSucc, j, k)),
   fun (i, j, k) ↦ (ey (i.succ, j, k) - ey (i.castSucc, j, k)) -
                   (ex (i, j.succ, k) - ex (i, j.castSucc, k)))

/-- Definitional unfolding lemma for `tensorCurl`. -/
lemma tensorCurl_def {px py pz : ℕ} (e : Cochain1 px py pz) :
    tensorCurl e =
      let (ex, ey, ez) := e
      (fun (i, j, k) ↦ (ez (i, j.succ, k) - ez (i, j.castSucc, k)) -
                       (ey (i, j, k.succ) - ey (i, j, k.castSucc)),
       fun (i, j, k) ↦ (ex (i, j, k.succ) - ex (i, j, k.castSucc)) -
                       (ez (i.succ, j, k) - ez (i.castSucc, j, k)),
       fun (i, j, k) ↦ (ey (i.succ, j, k) - ey (i.castSucc, j, k)) -
                       (ex (i, j.succ, k) - ex (i, j.castSucc, k))) := rfl

/-- Componentwise x-face evaluation of `tensorCurl`. -/
@[simp, grind =] lemma tensorCurl_fst_apply {px py pz : ℕ} (e : Cochain1 px py pz)
    (i : Fin (px + 1)) (j : Fin py) (k : Fin pz) :
    (tensorCurl e).1 (i, j, k) =
      (e.2.2 (i, j.succ, k) - e.2.2 (i, j.castSucc, k)) -
      (e.2.1 (i, j, k.succ) - e.2.1 (i, j, k.castSucc)) := rfl

/-- Componentwise y-face evaluation of `tensorCurl`. -/
@[simp, grind =] lemma tensorCurl_snd_fst_apply {px py pz : ℕ} (e : Cochain1 px py pz)
    (i : Fin px) (j : Fin (py + 1)) (k : Fin pz) :
    (tensorCurl e).2.1 (i, j, k) =
      (e.1 (i, j, k.succ) - e.1 (i, j, k.castSucc)) -
      (e.2.2 (i.succ, j, k) - e.2.2 (i.castSucc, j, k)) := rfl

/-- Componentwise z-face evaluation of `tensorCurl`. -/
@[simp, grind =] lemma tensorCurl_snd_snd_apply {px py pz : ℕ} (e : Cochain1 px py pz)
    (i : Fin px) (j : Fin py) (k : Fin (pz + 1)) :
    (tensorCurl e).2.2 (i, j, k) =
      (e.2.1 (i.succ, j, k) - e.2.1 (i.castSucc, j, k)) -
      (e.1 (i, j.succ, k) - e.1 (i, j.castSucc, k)) := rfl

/-- Horizontal-to-horizontal curl block `E^{(2,1)}_{∥,∥}`: vertical differences of horizontal edges
`(e_x, e_y, 0)` mapping into horizontal 2-forms `(-∂_z e_y, ∂_z e_x, 0)`. -/
def tensorCurlHorizHoriz {px py pz : ℕ} (e : Cochain1 px py pz) : Cochain2 px py pz :=
  let (ex, ey, _) := e
  (fun (i, j, k) ↦ -(ey (i, j, k.succ) - ey (i, j, k.castSucc)),
   fun (i, j, k) ↦ ex (i, j, k.succ) - ex (i, j, k.castSucc),
   0)

/-- Definitional unfolding lemma for `tensorCurlHorizHoriz`. -/
lemma tensorCurlHorizHoriz_def {px py pz : ℕ} (e : Cochain1 px py pz) :
    tensorCurlHorizHoriz e =
      let (ex, ey, _) := e
      (fun (i, j, k) ↦ -(ey (i, j, k.succ) - ey (i, j, k.castSucc)),
       fun (i, j, k) ↦ ex (i, j, k.succ) - ex (i, j, k.castSucc),
       0) := rfl

/-- Vertical-to-horizontal curl block `E^{(2,1)}_{∥,⊥}`: horizontal differences of vertical edges
`(0, 0, e_z)` mapping into horizontal 2-forms `(∂_y e_z, -∂_x e_z, 0)`. -/
def tensorCurlHorizVert {px py pz : ℕ} (e : Cochain1 px py pz) : Cochain2 px py pz :=
  let (_, _, ez) := e
  (fun (i, j, k) ↦ ez (i, j.succ, k) - ez (i, j.castSucc, k),
   fun (i, j, k) ↦ -(ez (i.succ, j, k) - ez (i.castSucc, j, k)),
   0)

/-- Definitional unfolding lemma for `tensorCurlHorizVert`. -/
lemma tensorCurlHorizVert_def {px py pz : ℕ} (e : Cochain1 px py pz) :
    tensorCurlHorizVert e =
      let (_, _, ez) := e
      (fun (i, j, k) ↦ ez (i, j.succ, k) - ez (i, j.castSucc, k),
       fun (i, j, k) ↦ -(ez (i.succ, j, k) - ez (i.castSucc, j, k)),
       0) := rfl

/-- Horizontal-to-vertical curl block `E^{(2,1)}_⊥`: horizontal curl of horizontal edges
`(e_x, e_y, 0)` mapping into vertical 2-forms `(0, 0, ∂_x e_y - ∂_y e_x)`. -/
def tensorCurlVertHoriz {px py pz : ℕ} (e : Cochain1 px py pz) : Cochain2 px py pz :=
  let (ex, ey, _) := e
  (0, 0, fun (i, j, k) ↦ (ey (i.succ, j, k) - ey (i.castSucc, j, k)) -
                         (ex (i, j.succ, k) - ex (i, j.castSucc, k)))

/-- Definitional unfolding lemma for `tensorCurlVertHoriz`. -/
lemma tensorCurlVertHoriz_def {px py pz : ℕ} (e : Cochain1 px py pz) :
    tensorCurlVertHoriz e =
      let (ex, ey, _) := e
      (0, 0, fun (i, j, k) ↦ (ey (i.succ, j, k) - ey (i.castSucc, j, k)) -
                             (ex (i, j.succ, k) - ex (i, j.castSucc, k))) := rfl

/-- Exact vanishing of the `(⊥, ⊥)` curl block: a purely vertical 1-form `(0, 0, e_z)` has
identically zero vertical 2-form curl component
(`[[E^{2,1}_{∥,∥}, E^{2,1}_{∥,⊥}], [E^{2,1}_⊥, 0]]`). -/
@[simp] theorem tensorCurl_vert_snd_snd_eq_zero {px py pz : ℕ}
    (ez : Fin (px + 1) × Fin (py + 1) × Fin pz → ℝ) :
    (tensorCurl ((0, 0, ez) : Cochain1 px py pz)).2.2 = 0 := by
  ext ⟨i, j, k⟩
  simp

/-- Exact 3-block horizontal–vertical decomposition of `tensorCurl`:
`E^{(2,1)} e = E^{(2,1)}_{∥,∥} e + E^{(2,1)}_{∥,⊥} e + E^{(2,1)}_⊥ e`. -/
theorem tensorCurl_eq_blocks {px py pz : ℕ} (e : Cochain1 px py pz) :
    tensorCurl e =
      tensorCurlHorizHoriz e + tensorCurlHorizVert e + tensorCurlVertHoriz e := by
  rcases e with ⟨ex, ey, ez⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext ⟨i, j, k⟩ <;>
    simp [tensorCurlHorizHoriz_def, tensorCurlHorizVert_def, tensorCurlVertHoriz_def] <;> ring

/-- Horizontal part of the discrete 3D divergence `E^{(3,2)}_∥ : Cochain2 → Cochain3`. -/
def tensorDivHoriz {px py pz : ℕ} (f : Cochain2 px py pz) : Cochain3 px py pz :=
  let (fx, fy, _) := f
  fun (i, j, k) ↦ (fx (i.succ, j, k) - fx (i.castSucc, j, k)) +
                  (fy (i, j.succ, k) - fy (i, j.castSucc, k))

/-- Definitional unfolding lemma for `tensorDivHoriz`. -/
lemma tensorDivHoriz_def {px py pz : ℕ} (f : Cochain2 px py pz) :
    tensorDivHoriz f =
      let (fx, fy, _) := f
      fun (i, j, k) ↦ (fx (i.succ, j, k) - fx (i.castSucc, j, k)) +
                      (fy (i, j.succ, k) - fy (i, j.castSucc, k)) := rfl

/-- Cellwise evaluation of `tensorDivHoriz`. -/
@[simp, grind =] lemma tensorDivHoriz_apply {px py pz : ℕ}
    (fx : Fin (px + 1) × Fin py × Fin pz → ℝ)
    (fy : Fin px × Fin (py + 1) × Fin pz → ℝ)
    (fz : Fin px × Fin py × Fin (pz + 1) → ℝ)
    (i : Fin px) (j : Fin py) (k : Fin pz) :
    tensorDivHoriz (fx, fy, fz) (i, j, k) =
      (fx (i.succ, j, k) - fx (i.castSucc, j, k)) +
      (fy (i, j.succ, k) - fy (i, j.castSucc, k)) := rfl

/-- Vertical part of the discrete 3D divergence `E^{(3,2)}_⊥ : Cochain2 → Cochain3`. -/
def tensorDivVert {px py pz : ℕ} (f : Cochain2 px py pz) : Cochain3 px py pz :=
  let (_, _, fz) := f
  fun (i, j, k) ↦ fz (i, j, k.succ) - fz (i, j, k.castSucc)

/-- Definitional unfolding lemma for `tensorDivVert`. -/
lemma tensorDivVert_def {px py pz : ℕ} (f : Cochain2 px py pz) :
    tensorDivVert f =
      let (_, _, fz) := f
      fun (i, j, k) ↦ fz (i, j, k.succ) - fz (i, j, k.castSucc) := rfl

/-- Cellwise evaluation of `tensorDivVert`. -/
@[simp, grind =] lemma tensorDivVert_apply {px py pz : ℕ}
    (fx : Fin (px + 1) × Fin py × Fin pz → ℝ)
    (fy : Fin px × Fin (py + 1) × Fin pz → ℝ)
    (fz : Fin px × Fin py × Fin (pz + 1) → ℝ)
    (i : Fin px) (j : Fin py) (k : Fin pz) :
    tensorDivVert (fx, fy, fz) (i, j, k) =
      fz (i, j, k.succ) - fz (i, j, k.castSucc) := rfl

/-- Discrete 3D tensor-product divergence `E^{(3,2)} : Cochain2 → Cochain3`:
`∂_x f_x + ∂_y f_y + ∂_z f_z`. -/
def tensorDiv {px py pz : ℕ} (f : Cochain2 px py pz) : Cochain3 px py pz :=
  let (fx, fy, fz) := f
  fun (i, j, k) ↦ (fx (i.succ, j, k) - fx (i.castSucc, j, k)) +
                  (fy (i, j.succ, k) - fy (i, j.castSucc, k)) +
                  (fz (i, j, k.succ) - fz (i, j, k.castSucc))

/-- Definitional unfolding lemma for `tensorDiv`. -/
lemma tensorDiv_def {px py pz : ℕ} (f : Cochain2 px py pz) :
    tensorDiv f =
      let (fx, fy, fz) := f
      fun (i, j, k) ↦ (fx (i.succ, j, k) - fx (i.castSucc, j, k)) +
                      (fy (i, j.succ, k) - fy (i, j.castSucc, k)) +
                      (fz (i, j, k.succ) - fz (i, j, k.castSucc)) := rfl

/-- Cellwise evaluation of `tensorDiv`. -/
@[simp, grind =] lemma tensorDiv_apply {px py pz : ℕ}
    (fx : Fin (px + 1) × Fin py × Fin pz → ℝ)
    (fy : Fin px × Fin (py + 1) × Fin pz → ℝ)
    (fz : Fin px × Fin py × Fin (pz + 1) → ℝ)
    (i : Fin px) (j : Fin py) (k : Fin pz) :
    tensorDiv (fx, fy, fz) (i, j, k) =
      (fx (i.succ, j, k) - fx (i.castSucc, j, k)) +
      (fy (i, j.succ, k) - fy (i, j.castSucc, k)) +
      (fz (i, j, k.succ) - fz (i, j, k.castSucc)) := rfl

/-- Exact horizontal–vertical (2+1) splitting of discrete divergence:
`E^{(3,2)} f = E^{(3,2)}_∥ f + E^{(3,2)}_⊥ f`. -/
theorem tensorDiv_eq_horiz_add_vert {px py pz : ℕ} (f : Cochain2 px py pz) :
    tensorDiv f = tensorDivHoriz f + tensorDivVert f := by
  rcases f with ⟨fx, fy, fz⟩
  ext ⟨i, j, k⟩
  rfl

/-! ### Cochain Complex Identities (`curl ∘ grad = 0`, `div ∘ curl = 0`) -/

/-- Exact discrete curl-of-gradient identity: `E^{(2,1)} (E^{(1,0)} φ) = 0`. -/
@[simp] theorem tensorCurl_tensorGrad {px py pz : ℕ} (φ : Cochain0 px py pz) :
    tensorCurl (tensorGrad φ) = 0 := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext ⟨i, j, k⟩; simp only [tensorCurl, tensorGrad, Prod.fst_zero, Pi.zero_apply]; ring
  · ext ⟨i, j, k⟩
    simp only [tensorCurl, tensorGrad, Prod.snd_zero, Prod.fst_zero, Pi.zero_apply]; ring
  · ext ⟨i, j, k⟩
    simp only [tensorCurl, tensorGrad, Prod.snd_zero, Pi.zero_apply]; ring

/-- Exact discrete divergence-of-curl identity: `E^{(3,2)} (E^{(2,1)} e) = 0`. -/
@[simp] theorem tensorDiv_tensorCurl {px py pz : ℕ} (e : Cochain1 px py pz) :
    tensorDiv (tensorCurl e) = 0 := by
  rcases e with ⟨ex, ey, ez⟩
  ext ⟨i, j, k⟩
  simp only [tensorDiv, tensorCurl, Pi.zero_apply]
  ring

/-! ### Full Discrete Poincaré Exactness on a Single 3D Reference Element -/

private lemma fin_eq_zero_of_diff_eq_zero :
    ∀ {m : ℕ} (g : Fin (m + 1) → ℝ),
      (∀ t : Fin m, g t.succ - g t.castSucc = 0) → ∀ a : Fin (m + 1), g a = g 0 := by
  intro m g hdiff a
  obtain ⟨k, hk⟩ := a
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk_lt : k < m := Nat.lt_of_succ_lt_succ hk
    have hstep := hdiff ⟨k, hk_lt⟩
    have hcast : (⟨k, hk_lt⟩ : Fin m).castSucc = ⟨k, Nat.lt_trans hk_lt (Nat.lt_succ_self m)⟩ := rfl
    have hsucc : (⟨k, hk_lt⟩ : Fin m).succ = ⟨k + 1, hk⟩ := rfl
    rw [hcast, hsucc] at hstep
    linarith [ih (Nat.lt_trans hk_lt (Nat.lt_succ_self m))]

/-- Exact `H^0 = ℝ` characterization on the 3D reference element: `tensorGrad φ = 0` iff `φ` is
constant across all `(px + 1)(py + 1)(pz + 1)` nodes. -/
theorem tensorGrad_eq_zero_iff {px py pz : ℕ} (φ : Cochain0 px py pz) :
    tensorGrad φ = 0 ↔ ∀ i j k, φ (i, j, k) = φ (0, 0, 0) := by
  constructor
  · intro h i j k
    have hx : ∀ (r : Fin px) (b : Fin (py + 1)) (c : Fin (pz + 1)),
        φ (r.succ, b, c) - φ (r.castSucc, b, c) = 0 := fun r b c ↦ by
      have := congrArg Prod.fst h
      exact congrFun this (r, b, c)
    have hy : ∀ (a : Fin (px + 1)) (s : Fin py) (c : Fin (pz + 1)),
        φ (a, s.succ, c) - φ (a, s.castSucc, c) = 0 := fun a s c ↦ by
      have := congrArg (Prod.fst ∘ Prod.snd) h
      exact congrFun this (a, s, c)
    have hz : ∀ (a : Fin (px + 1)) (b : Fin (py + 1)) (t : Fin pz),
        φ (a, b, t.succ) - φ (a, b, t.castSucc) = 0 := fun a b t ↦ by
      have := congrArg (Prod.snd ∘ Prod.snd) h
      exact congrFun this (a, b, t)
    calc φ (i, j, k)
        = φ (i, j, 0) := fin_eq_zero_of_diff_eq_zero (fun c ↦ φ (i, j, c)) (hz i j) k
      _ = φ (i, 0, 0) := fin_eq_zero_of_diff_eq_zero (fun b ↦ φ (i, b, 0)) (fun s ↦ hy i s 0) j
      _ = φ (0, 0, 0) := fin_eq_zero_of_diff_eq_zero (fun a ↦ φ (a, 0, 0)) (fun r ↦ hx r 0 0) i
  · intro hconst
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext ⟨i, j, k⟩; simp [tensorGrad, hconst i.succ j k, hconst i.castSucc j k]
    · ext ⟨i, j, k⟩; simp [tensorGrad, hconst i j.succ k, hconst i j.castSucc k]
    · ext ⟨i, j, k⟩; simp [tensorGrad, hconst i j k.succ, hconst i j k.castSucc]

private lemma sum_lt_succ_sub {m : ℕ} (w : Fin m → ℝ) (idx : Fin m) :
    (∑ r : Fin m, if r.val < idx.succ.val then w r else 0) -
    (∑ r : Fin m, if r.val < idx.castSucc.val then w r else 0) = w idx := by
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ r : Fin m,
      (if r.val < idx.succ.val then w r else 0) -
      (if r.val < idx.castSucc.val then w r else 0) =
      if r = idx then w r else 0 := by
    intro r
    simp only [Fin.val_succ, Fin.val_castSucc]
    by_cases heq : r = idx
    · subst heq; simp
    · have hne_val : r.val ≠ idx.val := fun h ↦ heq (Fin.ext h)
      by_cases hlt : r.val < idx.val
      · have hlt' : r.val < idx.val + 1 := Nat.lt_succ_of_lt hlt
        simp [hlt, hlt', heq]
      · have hlt' : ¬ r.val < idx.val + 1 := by omega
        simp [hlt, hlt', heq]
  simp_rw [hterm]
  simp

private lemma sum_lt_telescoping {m : ℕ} (g : Fin (m + 1) → ℝ) (idx : Fin (m + 1)) :
    (∑ r : Fin m, if r.val < idx.val then g r.succ - g r.castSucc else 0) =
    g idx - g 0 := by
  obtain ⟨n, hn⟩ := idx
  induction n with
  | zero =>
    have h0 : (⟨0, hn⟩ : Fin (m + 1)) = 0 := rfl
    rw [h0, sub_self]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    simp
  | succ n ih =>
    have hn_lt : n < m := Nat.lt_of_succ_lt_succ hn
    have hsplit :
        (∑ r : Fin m, if r.val < n + 1 then g r.succ - g r.castSucc else 0) =
        (∑ r : Fin m, if r.val < n then g r.succ - g r.castSucc else 0) +
        (g (⟨n, hn_lt⟩ : Fin m).succ - g (⟨n, hn_lt⟩ : Fin m).castSucc) := by
      have hdiff := sum_lt_succ_sub (fun r : Fin m ↦ g r.succ - g r.castSucc) ⟨n, hn_lt⟩
      simp only [Fin.val_succ, Fin.val_castSucc] at hdiff
      linarith
    change (∑ r : Fin m, if r.val < n + 1 then g r.succ - g r.castSucc else 0) =
      g ⟨n + 1, hn⟩ - g 0
    rw [hsplit, ih (Nat.lt_trans hn_lt (Nat.lt_succ_self m))]
    have hsucc : (⟨n, hn_lt⟩ : Fin m).succ = ⟨n + 1, hn⟩ := rfl
    have hcast : (⟨n, hn_lt⟩ : Fin m).castSucc = ⟨n, Nat.lt_trans hn_lt (Nat.lt_succ_self m)⟩ := rfl
    rw [hsucc, hcast]
    ring

/-- Exact `H^1 = 0` (discrete Poincaré lemma for 1-forms): a discrete 1-form `e` satisfies
`tensorCurl e = 0` iff `e = tensorGrad φ` for some discrete 0-form `φ`. -/
theorem tensorCurl_exact {px py pz : ℕ} (e : Cochain1 px py pz) :
    tensorCurl e = 0 ↔ ∃ φ : Cochain0 px py pz, tensorGrad φ = e := by
  constructor
  · intro hcurl
    rcases e with ⟨ex, ey, ez⟩
    have hcx : ∀ (i : Fin (px + 1)) (j : Fin py) (k : Fin pz),
        (ez (i, j.succ, k) - ez (i, j.castSucc, k)) -
        (ey (i, j, k.succ) - ey (i, j, k.castSucc)) = 0 := fun i j k ↦ by
      have := congrArg Prod.fst hcurl
      exact congrFun this (i, j, k)
    have hcy : ∀ (i : Fin px) (j : Fin (py + 1)) (k : Fin pz),
        (ex (i, j, k.succ) - ex (i, j, k.castSucc)) -
        (ez (i.succ, j, k) - ez (i.castSucc, j, k)) = 0 := fun i j k ↦ by
      have := congrArg (Prod.fst ∘ Prod.snd) hcurl
      exact congrFun this (i, j, k)
    have hcz : ∀ (i : Fin px) (j : Fin py) (k : Fin (pz + 1)),
        (ey (i.succ, j, k) - ey (i.castSucc, j, k)) -
        (ex (i, j.succ, k) - ex (i, j.castSucc, k)) = 0 := fun i j k ↦ by
      have := congrArg (Prod.snd ∘ Prod.snd) hcurl
      exact congrFun this (i, j, k)
    let φ : Cochain0 px py pz := fun (i, j, k) ↦
      (∑ r : Fin px, if r.val < i.val then ex (r, 0, 0) else 0) +
      (∑ s : Fin py, if s.val < j.val then ey (i, s, 0) else 0) +
      (∑ t : Fin pz, if t.val < k.val then ez (i, j, t) else 0)
    refine ⟨φ, Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · ext ⟨i, j, k⟩
      simp only [tensorGrad, φ]
      have hx0 : (∑ r : Fin px, if r.val < i.succ.val then ex (r, 0, 0) else 0) -
          (∑ r : Fin px, if r.val < i.castSucc.val then ex (r, 0, 0) else 0) = ex (i, 0, 0) :=
        sum_lt_succ_sub (fun r ↦ ex (r, 0, 0)) i
      have hys :
          (∑ s : Fin py, if s.val < j.val then ey (i.succ, s, 0) else 0) -
          (∑ s : Fin py, if s.val < j.val then ey (i.castSucc, s, 0) else 0) =
          ex (i, j, 0) - ex (i, 0, 0) := by
        rw [← Finset.sum_sub_distrib]
        have h1 : ∀ s : Fin py,
            (if s.val < j.val then ey (i.succ, s, 0) else 0) -
            (if s.val < j.val then ey (i.castSucc, s, 0) else 0) =
            if s.val < j.val then ex (i, s.succ, 0) - ex (i, s.castSucc, 0) else 0 := by
          intro s; split_ifs
          · linarith [hcz i s 0]
          · ring
        simp_rw [h1]
        exact sum_lt_telescoping (fun b ↦ ex (i, b, 0)) j
      have hzt :
          (∑ t : Fin pz, if t.val < k.val then ez (i.succ, j, t) else 0) -
          (∑ t : Fin pz, if t.val < k.val then ez (i.castSucc, j, t) else 0) =
          ex (i, j, k) - ex (i, j, 0) := by
        rw [← Finset.sum_sub_distrib]
        have h2 : ∀ t : Fin pz,
            (if t.val < k.val then ez (i.succ, j, t) else 0) -
            (if t.val < k.val then ez (i.castSucc, j, t) else 0) =
            if t.val < k.val then ex (i, j, t.succ) - ex (i, j, t.castSucc) else 0 := by
          intro t; split_ifs
          · linarith [hcy i j t]
          · ring
        simp_rw [h2]
        exact sum_lt_telescoping (fun c ↦ ex (i, j, c)) k
      linarith
    · ext ⟨i, j, k⟩
      simp only [tensorGrad, φ]
      have hy0 : (∑ s : Fin py, if s.val < j.succ.val then ey (i, s, 0) else 0) -
          (∑ s : Fin py, if s.val < j.castSucc.val then ey (i, s, 0) else 0) = ey (i, j, 0) :=
        sum_lt_succ_sub (fun s ↦ ey (i, s, 0)) j
      have hzt :
          (∑ t : Fin pz, if t.val < k.val then ez (i, j.succ, t) else 0) -
          (∑ t : Fin pz, if t.val < k.val then ez (i, j.castSucc, t) else 0) =
          ey (i, j, k) - ey (i, j, 0) := by
        rw [← Finset.sum_sub_distrib]
        have h2 : ∀ t : Fin pz,
            (if t.val < k.val then ez (i, j.succ, t) else 0) -
            (if t.val < k.val then ez (i, j.castSucc, t) else 0) =
            if t.val < k.val then ey (i, j, t.succ) - ey (i, j, t.castSucc) else 0 := by
          intro t; split_ifs
          · linarith [hcx i j t]
          · ring
        simp_rw [h2]
        exact sum_lt_telescoping (fun c ↦ ey (i, j, c)) k
      linarith
    · ext ⟨i, j, k⟩
      simp only [tensorGrad, φ]
      have hz0 : (∑ t : Fin pz, if t.val < k.succ.val then ez (i, j, t) else 0) -
          (∑ t : Fin pz, if t.val < k.castSucc.val then ez (i, j, t) else 0) = ez (i, j, k) :=
        sum_lt_succ_sub (fun t ↦ ez (i, j, t)) k
      linarith
  · rintro ⟨φ, rfl⟩
    exact tensorCurl_tensorGrad φ

/-- Exact `H^2 = 0` (discrete Poincaré lemma for divergence-free 2-forms): a discrete 2-form `f`
satisfies `tensorDiv f = 0` iff `f = tensorCurl e` for some discrete 1-form `e`. -/
theorem tensorDiv_exact {px py pz : ℕ} (f : Cochain2 px py pz) :
    tensorDiv f = 0 ↔ ∃ e : Cochain1 px py pz, tensorCurl e = f := by
  constructor
  · intro hdiv
    rcases f with ⟨fx, fy, fz⟩
    have hd : ∀ (i : Fin px) (j : Fin py) (k : Fin pz),
        (fx (i.succ, j, k) - fx (i.castSucc, j, k)) +
        (fy (i, j.succ, k) - fy (i, j.castSucc, k)) +
        (fz (i, j, k.succ) - fz (i, j, k.castSucc)) = 0 :=
      fun i j k ↦ congrFun hdiv (i, j, k)
    let ez : Fin (px + 1) × Fin (py + 1) × Fin pz → ℝ := fun _ ↦ 0
    let ex : Fin px × Fin (py + 1) × Fin (pz + 1) → ℝ := fun (i, j, k) ↦
      ∑ t : Fin pz, if t.val < k.val then fy (i, j, t) else 0
    let ey : Fin (px + 1) × Fin py × Fin (pz + 1) → ℝ := fun (i, j, k) ↦
      (∑ r : Fin px, if r.val < i.val then fz (r, j, 0) else 0) -
      (∑ t : Fin pz, if t.val < k.val then fx (i, j, t) else 0)
    refine ⟨(ex, ey, ez), Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · ext ⟨i, j, k⟩
      simp only [tensorCurl, ez, ey, sub_self, zero_sub]
      have hstep := sum_lt_succ_sub (fun t ↦ fx (i, j, t)) k
      linarith
    · ext ⟨i, j, k⟩
      simp only [tensorCurl, ez, ex, sub_self, sub_zero]
      exact sum_lt_succ_sub (fun t ↦ fy (i, j, t)) k
    · ext ⟨i, j, k⟩
      simp only [tensorCurl, ex, ey]
      have hx0 : (∑ r : Fin px, if r.val < i.succ.val then fz (r, j, 0) else 0) -
          (∑ r : Fin px, if r.val < i.castSucc.val then fz (r, j, 0) else 0) = fz (i, j, 0) :=
        sum_lt_succ_sub (fun r ↦ fz (r, j, 0)) i
      have hzt :
          -((∑ t : Fin pz, if t.val < k.val then fx (i.succ, j, t) else 0) -
            (∑ t : Fin pz, if t.val < k.val then fx (i.castSucc, j, t) else 0)) -
          ((∑ t : Fin pz, if t.val < k.val then fy (i, j.succ, t) else 0) -
           (∑ t : Fin pz, if t.val < k.val then fy (i, j.castSucc, t) else 0)) =
          fz (i, j, k) - fz (i, j, 0) := by
        have hcomb :
            ∀ t : Fin pz,
              -((if t.val < k.val then fx (i.succ, j, t) else 0) -
                (if t.val < k.val then fx (i.castSucc, j, t) else 0)) -
              ((if t.val < k.val then fy (i, j.succ, t) else 0) -
               (if t.val < k.val then fy (i, j.castSucc, t) else 0)) =
              if t.val < k.val then fz (i, j, t.succ) - fz (i, j, t.castSucc) else 0 := by
          intro t; split_ifs
          · have h := hd i j t; linarith
          · ring
        have hsum_eq :
            -((∑ t : Fin pz, if t.val < k.val then fx (i.succ, j, t) else 0) -
              (∑ t : Fin pz, if t.val < k.val then fx (i.castSucc, j, t) else 0)) -
            ((∑ t : Fin pz, if t.val < k.val then fy (i, j.succ, t) else 0) -
             (∑ t : Fin pz, if t.val < k.val then fy (i, j.castSucc, t) else 0)) =
            ∑ t : Fin pz, if t.val < k.val then
              fz (i, j, t.succ) - fz (i, j, t.castSucc) else 0 := by
          simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun t _ ↦ hcomb t
        rw [hsum_eq]
        exact sum_lt_telescoping (fun t ↦ fz (i, j, t)) k
      linarith
  · rintro ⟨e, rfl⟩
    exact tensorDiv_tensorCurl e

/-- Exact `H^3 = 0` (surjectivity of discrete divergence): every discrete 3-form `q` is the
divergence of a purely vertical discrete 2-form `(0, 0, f_z)`. -/
theorem tensorDiv_surjective (px py pz : ℕ) :
    Function.Surjective (@tensorDiv px py pz) := by
  intro q
  refine ⟨(0, 0, fun (i, j, k) ↦ ∑ t : Fin pz, if t.val < k.val then q (i, j, t) else 0), ?_⟩
  ext ⟨i, j, k⟩
  simp only [tensorDiv, Pi.zero_apply, sub_self, zero_add]
  exact sum_lt_succ_sub (fun t ↦ q (i, j, t)) k

/-! ### Non-Vacuity & Separation Witnesses -/

/-- Non-vacuity witness on `px = py = pz = 1`: there exists a discrete 1-form with non-zero
discrete curl (`tensorCurl e ≠ 0`, hence `e ∉ im tensorGrad`). -/
theorem exists_tensorCurl_ne_zero :
    ∃ e : Cochain1 1 1 1, tensorCurl e ≠ 0 := by
  refine ⟨(0, fun (i, _, _) ↦ if i.val = 1 then 1 else 0, 0), ?_⟩
  intro h
  have hz := congrFun (congrArg (Prod.snd ∘ Prod.snd) h) (0, 0, 0)
  simp [tensorCurl] at hz

/-- Non-vacuity witness on `px = py = pz = 1`: there exists a discrete 2-form with non-zero
discrete divergence (`tensorDiv f ≠ 0`, hence `f ∉ im tensorCurl`). -/
theorem exists_tensorDiv_ne_zero :
    ∃ f : Cochain2 1 1 1, tensorDiv f ≠ 0 := by
  refine ⟨(0, 0, fun (_, _, k) ↦ if k.val = 1 then 1 else 0), ?_⟩
  intro h
  have hz := congrFun h (0, 0, 0)
  simp [tensorDiv] at hz

end FiniteElement
