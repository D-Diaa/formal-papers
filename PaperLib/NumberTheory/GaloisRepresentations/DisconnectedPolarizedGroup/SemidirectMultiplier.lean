module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The Clozel–Harris–Taylor Disconnected Group $\mathcal{G}_n$, Multiplier Character, and Sign Laws

For $n \in \mathbb{N}$ and a commutative ring $R$, Clozel, Harris, and Taylor (*Automorphy for some
$\ell$-adic lifts of automorphic mod $\ell$ Galois representations*, Publ. Math. IHÉS **108**
(2008), 1–181, §1.1 and Lemma 2.1.1) introduce the disconnected algebraic group
$$\mathcal{G}_n(R) = (\mathrm{GL}_n(R) \times \mathrm{GL}_1(R)) \rtimes \{1, \jmath\}, \qquad
\jmath^2 = 1, \qquad \jmath (g, \mu) \jmath^{-1} = \bigl(\mu (g^{\mathsf{T}})^{-1}, \mu\bigr),$$
with multiplier character $\nu : \mathcal{G}_n(R) \to R^\times$ normalized by $\nu(g, \mu) = \mu$
and $\nu(\jmath) = -1$. Every odd-coset involution $x = \langle J, a, 1 \rangle$ ($x^2 = 1$)
satisfies $J^{\mathsf{T}} = -\nu(x) J$, forcing $\nu(x) = -1$ and $J^{\mathsf{T}} = J$ whenever
$n$ is odd.

## Main declarations

* `glTranspose`, `PolarizedGroupElem`, `instGroupPolarizedGroupElem`: transpose on $\mathrm{GL}_n$
  and the CHT disconnected group $\mathcal{G}_n(R)$.
* `connectedEmb`, `componentHom`, `jElem`, `jSplitHom`, `jElem_conj_connectedEmb`: split short
  exact sequence, coset decomposition, and $\jmath$-conjugation identity.
* `oddCoset_conj_mk`, `commute_oddCoset_iff`, `oddCoset_sq_mk`, `oddCoset_sq_eq_one_iff`,
  `IsOddCosetInvolution`: odd-coset conjugation, similitude centralizers, and involutions.
* `multiplierHom`, `multiplierHom_jElem`, `transpose_mat_eq_neg_multiplierHom_smul`: exact CHT
  multiplier character $\nu$ with $\nu(\jmath) = -1$ and Lemma 2.1.1 identity
  $J^{\mathsf{T}} = -\nu(x) J$.
* `multiplierHom_eq_neg_one_of_odd`, `cht_odd_dimension_involution_rigidity`, `mapRingHom`:
  odd-dimension involution sign rigidity and base-change functoriality.
* `orthInvolution`, `signedOrthInvolution`, `sympInvolution2`, `orderFourOddElem1`: concrete
  producers over $\mathbb{Z}, \mathbb{Q}, \mathbb{C}$ and three sharpness counterexamples.

## References

* L. Clozel, M. Harris, and R. Taylor, Publ. Math. Inst. Hautes Études Sci. **108** (2008),
  §1.1 (pp. 6–8) and Lemma 2.1.1 (p. 19).
* J. Bellaïche and G. Chenevier, Astérisque **324** (2009), §1.1.
-/

@[expose] public section

namespace GaloisRepresentations.DisconnectedPolarizedGroup.SemidirectMultiplier

private lemma zmod2_eq_zero_or_one : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide

private lemma fin2_eq_zero_or_one : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl

private lemma matrix_fin2_ext {R : Type*} (A B : Matrix (Fin 2) (Fin 2) R)
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  rcases fin2_eq_zero_or_one i with rfl | rfl
  · rcases fin2_eq_zero_or_one j with rfl | rfl
    · exact h00
    · exact h01
  · rcases fin2_eq_zero_or_one j with rfl | rfl
    · exact h10
    · exact h11

private lemma val_scalar_mul_mat {n : ℕ} {R : Type*} [CommRing R] (u : Rˣ)
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    ((Units.map (Matrix.scalar (Fin n)).toMonoidHom u * g :
      Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      (u : R) • (g : Matrix (Fin n) (Fin n) R) := by
  ext i j
  change (Matrix.diagonal (fun _ : Fin n => (u : R)) * (g : Matrix (Fin n) (Fin n) R)) i j =
    (u : R) * (g : Matrix (Fin n) (Fin n) R) i j
  rw [Matrix.diagonal_mul]

section Contragredient

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Matrix transpose on `Matrix.GeneralLinearGroup (Fin n) R`. -/
def glTranspose (g : Matrix.GeneralLinearGroup (Fin n) R) :
    Matrix.GeneralLinearGroup (Fin n) R :=
  (Matrix.GeneralLinearGroup.transposeMulEquiv (Fin n) g).unop

/-- Coercing `glTranspose g` to a matrix yields `(g : Matrix (Fin n) (Fin n) R).transpose`. -/
@[scoped simp] lemma val_glTranspose (g : Matrix.GeneralLinearGroup (Fin n) R) :
    (glTranspose g : Matrix (Fin n) (Fin n) R) = (g : Matrix (Fin n) (Fin n) R).transpose := rfl

/-- The transpose of `1` in `GL_n(R)` is `1`. -/
@[simp] lemma glTranspose_one : glTranspose (1 : Matrix.GeneralLinearGroup (Fin n) R) = 1 := by
  unfold glTranspose
  rw [map_one]
  rfl

/-- Matrix transpose on `GL_n(R)` reverses multiplication order. -/
lemma glTranspose_mul (g h : Matrix.GeneralLinearGroup (Fin n) R) :
    glTranspose (g * h) = glTranspose h * glTranspose g := by
  unfold glTranspose
  rw [map_mul, MulOpposite.unop_mul]

/-- Matrix transpose on `GL_n(R)` commutes with group inversion. -/
@[simp] lemma glTranspose_inv (g : Matrix.GeneralLinearGroup (Fin n) R) :
    glTranspose g⁻¹ = (glTranspose g)⁻¹ := by
  unfold glTranspose
  rw [map_inv, MulOpposite.unop_inv]

/-- Applying `glTranspose` twice returns the original element of `GL_n(R)`. -/
@[simp] lemma glTranspose_glTranspose (g : Matrix.GeneralLinearGroup (Fin n) R) :
    glTranspose (glTranspose g) = g := by
  ext i j
  rfl

/-- Scalar matrices in `GL_n(R)` are fixed under `glTranspose`. -/
lemma glTranspose_scalar (u : Rˣ) :
    glTranspose (Units.map (Matrix.scalar (Fin n)).toMonoidHom u) =
      Units.map (Matrix.scalar (Fin n)).toMonoidHom u := by
  apply Units.ext
  exact Matrix.diagonal_transpose (fun _ : Fin n => (u : R))

/-- `glTranspose` commutes with `Matrix.GeneralLinearGroup.map` along any ring homomorphism. -/
lemma map_glTranspose {S : Type*} [CommRing S] (f : R →+* S)
    (g : Matrix.GeneralLinearGroup (Fin n) R) :
    Matrix.GeneralLinearGroup.map f (glTranspose g) =
      glTranspose (Matrix.GeneralLinearGroup.map f g) := by
  ext i j
  rfl

private lemma scalar_mul_comm (u : Rˣ) (g : Matrix.GeneralLinearGroup (Fin n) R) :
    Units.map (Matrix.scalar (Fin n)).toMonoidHom u * g =
      g * Units.map (Matrix.scalar (Fin n)).toMonoidHom u :=
  Matrix.GeneralLinearGroup.scalar_commute u g

/-- Involutivity of the twisted contragredient matrix action $g \mapsto \mu g^{-\mathsf{T}}$. -/
lemma cht_involution_mat_involutive (g : Matrix.GeneralLinearGroup (Fin n) R) (μ : Rˣ) :
    Units.map (Matrix.scalar (Fin n)).toMonoidHom μ *
        (glTranspose (Units.map (Matrix.scalar (Fin n)).toMonoidHom μ * (glTranspose g)⁻¹))⁻¹ =
      g := by
  rw [glTranspose_mul, glTranspose_inv, glTranspose_glTranspose, glTranspose_scalar]
  rw [mul_inv_rev, inv_inv, ← mul_assoc, ← map_inv, ← map_mul, mul_inv_cancel, map_one, one_mul]

/-- Multiplicativity of the twisted contragredient action
$(g, \mu) \mapsto \mu g^{-\mathsf{T}}$. -/
lemma cht_involution_mat_mul (g h : Matrix.GeneralLinearGroup (Fin n) R) (μ ν : Rˣ) :
    Units.map (Matrix.scalar (Fin n)).toMonoidHom (μ * ν) * (glTranspose (g * h))⁻¹ =
      (Units.map (Matrix.scalar (Fin n)).toMonoidHom μ * (glTranspose g)⁻¹) *
        (Units.map (Matrix.scalar (Fin n)).toMonoidHom ν * (glTranspose h)⁻¹) := by
  rw [map_mul, glTranspose_mul, mul_inv_rev]
  calc
    (Units.map (Matrix.scalar (Fin n)).toMonoidHom μ *
        Units.map (Matrix.scalar (Fin n)).toMonoidHom ν) *
        ((glTranspose g)⁻¹ * (glTranspose h)⁻¹)
      = Units.map (Matrix.scalar (Fin n)).toMonoidHom μ *
          (Units.map (Matrix.scalar (Fin n)).toMonoidHom ν * (glTranspose g)⁻¹) *
          (glTranspose h)⁻¹ := by simp only [mul_assoc]
    _ = Units.map (Matrix.scalar (Fin n)).toMonoidHom μ *
          ((glTranspose g)⁻¹ * Units.map (Matrix.scalar (Fin n)).toMonoidHom ν) *
          (glTranspose h)⁻¹ := by rw [scalar_mul_comm ν (glTranspose g)⁻¹]
    _ = (Units.map (Matrix.scalar (Fin n)).toMonoidHom μ * (glTranspose g)⁻¹) *
          (Units.map (Matrix.scalar (Fin n)).toMonoidHom ν * (glTranspose h)⁻¹) := by
        simp only [mul_assoc]

end Contragredient

section PolarizedGroup

/-- An element of the Clozel–Harris–Taylor disconnected algebraic group
$\mathcal{G}_n(R) = (\mathrm{GL}_n(R) \times \mathrm{GL}_1(R)) \rtimes \{1, \jmath\}$. -/
@[ext]
structure PolarizedGroupElem (n : ℕ) (R : Type*) [CommRing R] where
  /-- Underlying `n × n` invertible matrix in `GL_n(R)`. -/
  mat : Matrix.GeneralLinearGroup (Fin n) R
  /-- Underlying similitude coordinate in `Rˣ` (on the odd coset, $\nu(x) = -\mathrm{sim}(x)$). -/
  sim : Rˣ
  /-- Component parity in `ZMod 2`: `0` for $\mathcal{G}_n^0$, `1` for $\mathcal{G}_n^0 \jmath$. -/
  comp : ZMod 2

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Identity element `⟨1, 1, 0⟩` of `PolarizedGroupElem n R`. -/
scoped instance instOnePolarizedGroupElem : One (PolarizedGroupElem n R) := ⟨⟨1, 1, 0⟩⟩

/-- Default element `1` of `PolarizedGroupElem n R`. -/
scoped instance instInhabitedPolarizedGroupElem : Inhabited (PolarizedGroupElem n R) := ⟨1⟩

/-- Semidirect multiplication on `PolarizedGroupElem n R`. -/
scoped instance instMulPolarizedGroupElem : Mul (PolarizedGroupElem n R) where
  mul x y :=
    if x.comp = 0 then ⟨x.mat * y.mat, x.sim * y.sim, y.comp⟩
    else ⟨x.mat * (Units.map (Matrix.scalar (Fin n)).toMonoidHom y.sim * (glTranspose y.mat)⁻¹),
      x.sim * y.sim, 1 + y.comp⟩

/-- Explicit semidirect inversion on `PolarizedGroupElem n R`. -/
scoped instance instInvPolarizedGroupElem : Inv (PolarizedGroupElem n R) where
  inv x :=
    if x.comp = 0 then ⟨x.mat⁻¹, x.sim⁻¹, 0⟩
    else ⟨Units.map (Matrix.scalar (Fin n)).toMonoidHom x.sim⁻¹ * glTranspose x.mat, x.sim⁻¹, 1⟩

/-- Unfolding formula for multiplication in `PolarizedGroupElem n R`. -/
lemma mul_def (x y : PolarizedGroupElem n R) :
    x * y =
      if x.comp = 0 then ⟨x.mat * y.mat, x.sim * y.sim, y.comp⟩
      else ⟨x.mat * (Units.map (Matrix.scalar (Fin n)).toMonoidHom y.sim * (glTranspose y.mat)⁻¹),
        x.sim * y.sim, 1 + y.comp⟩ := rfl

/-- Unfolding formula for inversion in `PolarizedGroupElem n R`. -/
lemma inv_def (x : PolarizedGroupElem n R) :
    x⁻¹ =
      if x.comp = 0 then ⟨x.mat⁻¹, x.sim⁻¹, 0⟩
      else ⟨Units.map (Matrix.scalar (Fin n)).toMonoidHom x.sim⁻¹ * glTranspose x.mat,
        x.sim⁻¹, 1⟩ := rfl

/-- Matrix coordinate of `1 : PolarizedGroupElem n R`. -/
@[simp] lemma one_mat : (1 : PolarizedGroupElem n R).mat = 1 := rfl

/-- Similitude coordinate of `1 : PolarizedGroupElem n R`. -/
@[simp] lemma one_sim : (1 : PolarizedGroupElem n R).sim = 1 := rfl

/-- Component coordinate of `1 : PolarizedGroupElem n R`. -/
@[simp] lemma one_comp : (1 : PolarizedGroupElem n R).comp = 0 := rfl

/-- The `sim` coordinate is multiplicative across both components of $\mathcal{G}_n(R)$. -/
@[simp] lemma mul_sim (x y : PolarizedGroupElem n R) : (x * y).sim = x.sim * y.sim := by
  rw [mul_def]
  split_ifs
  · rfl
  · rfl

/-- The `comp` coordinate in `ZMod 2` is additive under group multiplication. -/
@[simp] lemma mul_comp (x y : PolarizedGroupElem n R) : (x * y).comp = x.comp + y.comp := by
  rw [mul_def]
  rcases zmod2_eq_zero_or_one x.comp with hx | hx
  · simp [hx]
  · rw [hx]
    rfl

/-- Matrix coordinate of `x * y` when `x.comp = 0`. -/
lemma mul_mat_of_comp_zero {x : PolarizedGroupElem n R} (hx : x.comp = 0)
    (y : PolarizedGroupElem n R) : (x * y).mat = x.mat * y.mat := by
  rw [mul_def, hx]
  rfl

/-- Matrix coordinate of `x * y` when `x.comp = 1`. -/
lemma mul_mat_of_comp_one {x : PolarizedGroupElem n R} (hx : x.comp = 1)
    (y : PolarizedGroupElem n R) :
    (x * y).mat =
      x.mat * (Units.map (Matrix.scalar (Fin n)).toMonoidHom y.sim * (glTranspose y.mat)⁻¹) := by
  rw [mul_def, hx]
  rfl

/-- Left multiplication by an explicit identity-component triple `⟨g, μ, 0⟩`. -/
@[scoped simp] lemma mk_zero_mul (g : Matrix.GeneralLinearGroup (Fin n) R) (μ : Rˣ)
    (y : PolarizedGroupElem n R) :
    (⟨g, μ, 0⟩ : PolarizedGroupElem n R) * y = ⟨g * y.mat, μ * y.sim, y.comp⟩ := rfl

/-- Left multiplication by an explicit odd-coset triple `⟨g, μ, 1⟩`. -/
@[scoped simp] lemma mk_one_mul (g : Matrix.GeneralLinearGroup (Fin n) R) (μ : Rˣ)
    (y : PolarizedGroupElem n R) :
    (⟨g, μ, 1⟩ : PolarizedGroupElem n R) * y =
      ⟨g * (Units.map (Matrix.scalar (Fin n)).toMonoidHom y.sim * (glTranspose y.mat)⁻¹),
        μ * y.sim, 1 + y.comp⟩ :=
  PolarizedGroupElem.ext (mul_mat_of_comp_one (x := ⟨g, μ, 1⟩) rfl y) rfl (mul_comp ⟨g, μ, 1⟩ y)

/-- Inversion inverts the `sim` coordinate. -/
@[simp] lemma inv_sim (x : PolarizedGroupElem n R) : (x⁻¹).sim = x.sim⁻¹ := by
  rw [inv_def]
  split_ifs
  · rfl
  · rfl

/-- Inversion preserves the `comp` coordinate in `ZMod 2`. -/
@[simp] lemma inv_comp (x : PolarizedGroupElem n R) : (x⁻¹).comp = x.comp := by
  rw [inv_def]
  rcases zmod2_eq_zero_or_one x.comp with hx | hx
  · rw [hx]
    rfl
  · rw [hx]
    rfl

/-- Matrix coordinate of `x⁻¹` when `x.comp = 0`. -/
lemma inv_mat_of_comp_zero {x : PolarizedGroupElem n R} (hx : x.comp = 0) :
    (x⁻¹).mat = x.mat⁻¹ := by
  rw [inv_def, hx]
  rfl

/-- Matrix coordinate of `x⁻¹` when `x.comp = 1`. -/
lemma inv_mat_of_comp_one {x : PolarizedGroupElem n R} (hx : x.comp = 1) :
    (x⁻¹).mat = Units.map (Matrix.scalar (Fin n)).toMonoidHom x.sim⁻¹ * glTranspose x.mat := by
  rw [inv_def, hx]
  rfl

/-- Explicit inverse of an identity-component triple `⟨g, μ, 0⟩`. -/
@[scoped simp] lemma mk_zero_inv (g : Matrix.GeneralLinearGroup (Fin n) R) (μ : Rˣ) :
    (⟨g, μ, 0⟩ : PolarizedGroupElem n R)⁻¹ = ⟨g⁻¹, μ⁻¹, 0⟩ := rfl

/-- Explicit inverse of an odd-coset triple `⟨g, μ, 1⟩`. -/
@[scoped simp] lemma mk_one_inv (g : Matrix.GeneralLinearGroup (Fin n) R) (μ : Rˣ) :
    (⟨g, μ, 1⟩ : PolarizedGroupElem n R)⁻¹ =
      ⟨Units.map (Matrix.scalar (Fin n)).toMonoidHom μ⁻¹ * glTranspose g, μ⁻¹, 1⟩ :=
  PolarizedGroupElem.ext (inv_mat_of_comp_one (x := ⟨g, μ, 1⟩) rfl) rfl (inv_comp ⟨g, μ, 1⟩)

/-- Associativity of the semidirect multiplication on `PolarizedGroupElem n R`. -/
lemma polarized_mul_assoc (x y z : PolarizedGroupElem n R) : x * y * z = x * (y * z) := by
  apply PolarizedGroupElem.ext
  · rcases zmod2_eq_zero_or_one x.comp with hx | hx
    · have hxy_comp : (x * y).comp = y.comp := by rw [mul_comp, hx, zero_add]
      rcases zmod2_eq_zero_or_one y.comp with hy | hy
      · rw [mul_mat_of_comp_zero (hxy_comp.trans hy), mul_mat_of_comp_zero hx]
        rw [mul_mat_of_comp_zero hx, mul_mat_of_comp_zero hy]
        exact mul_assoc x.mat y.mat z.mat
      · rw [mul_mat_of_comp_one (hxy_comp.trans hy), mul_mat_of_comp_zero hx]
        rw [mul_mat_of_comp_zero hx, mul_mat_of_comp_one hy]
        exact mul_assoc x.mat y.mat _
    · rcases zmod2_eq_zero_or_one y.comp with hy | hy
      · have hxy_comp : (x * y).comp = 1 := by rw [mul_comp, hx, hy, add_zero]
        rw [mul_mat_of_comp_one hxy_comp, mul_mat_of_comp_one hx]
        rw [mul_mat_of_comp_one hx, mul_mat_of_comp_zero hy, mul_sim]
        rw [cht_involution_mat_mul y.mat z.mat y.sim z.sim]
        exact mul_assoc x.mat _ _
      · have hxy_comp : (x * y).comp = 0 := by rw [mul_comp, hx, hy, zmod2_one_add_one]
        rw [mul_mat_of_comp_zero hxy_comp, mul_mat_of_comp_one hx]
        rw [mul_mat_of_comp_one hx, mul_mat_of_comp_one hy, mul_sim]
        rw [cht_involution_mat_mul y.mat _ y.sim z.sim, cht_involution_mat_involutive z.mat z.sim]
        exact mul_assoc x.mat _ z.mat
  · simp only [mul_sim]
    exact mul_assoc x.sim y.sim z.sim
  · simp only [mul_comp]
    exact add_assoc x.comp y.comp z.comp

/-- Left inverse cancellation law on `PolarizedGroupElem n R`. -/
lemma polarized_inv_mul_cancel (x : PolarizedGroupElem n R) : x⁻¹ * x = 1 := by
  apply PolarizedGroupElem.ext
  · rcases zmod2_eq_zero_or_one x.comp with hx | hx
    · have hinv_comp : (x⁻¹).comp = 0 := by rw [inv_comp, hx]
      rw [mul_mat_of_comp_zero hinv_comp, inv_mat_of_comp_zero hx, inv_mul_cancel, one_mat]
    · have hinv_comp : (x⁻¹).comp = 1 := by rw [inv_comp, hx]
      rw [mul_mat_of_comp_one hinv_comp, inv_mat_of_comp_one hx, one_mat]
      calc
        (Units.map (Matrix.scalar (Fin n)).toMonoidHom x.sim⁻¹ * glTranspose x.mat) *
            (Units.map (Matrix.scalar (Fin n)).toMonoidHom x.sim * (glTranspose x.mat)⁻¹)
          = Units.map (Matrix.scalar (Fin n)).toMonoidHom x.sim⁻¹ *
              (glTranspose x.mat * Units.map (Matrix.scalar (Fin n)).toMonoidHom x.sim) *
              (glTranspose x.mat)⁻¹ := by simp only [mul_assoc]
        _ = Units.map (Matrix.scalar (Fin n)).toMonoidHom x.sim⁻¹ *
              (Units.map (Matrix.scalar (Fin n)).toMonoidHom x.sim * glTranspose x.mat) *
              (glTranspose x.mat)⁻¹ := by rw [← scalar_mul_comm x.sim (glTranspose x.mat)]
        _ = (Units.map (Matrix.scalar (Fin n)).toMonoidHom x.sim⁻¹ *
              Units.map (Matrix.scalar (Fin n)).toMonoidHom x.sim) *
              (glTranspose x.mat * (glTranspose x.mat)⁻¹) := by simp only [mul_assoc]
        _ = 1 := by rw [← map_mul, inv_mul_cancel, map_one, mul_inv_cancel, mul_one]
  · rw [mul_sim, inv_sim, inv_mul_cancel, one_sim]
  · rw [mul_comp, inv_comp, one_comp]
    rcases zmod2_eq_zero_or_one x.comp with hx | hx
    · rw [hx, add_zero]
    · rw [hx, zmod2_one_add_one]

/-- The Clozel–Harris–Taylor semidirect `Group` instance on `PolarizedGroupElem n R`. -/
scoped instance instGroupPolarizedGroupElem : Group (PolarizedGroupElem n R) where
  mul_assoc := polarized_mul_assoc
  one_mul x := by
    apply PolarizedGroupElem.ext
    · rw [mul_mat_of_comp_zero one_comp, one_mat, one_mul]
    · rw [mul_sim, one_sim, one_mul]
    · rw [mul_comp, one_comp, zero_add]
  mul_one x := by
    apply PolarizedGroupElem.ext
    · rcases zmod2_eq_zero_or_one x.comp with hx | hx
      · rw [mul_mat_of_comp_zero hx, one_mat, mul_one]
      · rw [mul_mat_of_comp_one hx, one_sim, one_mat, map_one, glTranspose_one, inv_one]
        rw [mul_one, mul_one]
    · rw [mul_sim, one_sim, mul_one]
    · rw [mul_comp, one_comp, add_zero]
  inv_mul_cancel := polarized_inv_mul_cancel

end PolarizedGroup

/-- Embedding of the identity component $\mathrm{GL}_n(R) \times R^\times \to \mathcal{G}_n(R)$
sending $(g, \mu) \mapsto \langle g, \mu, 0 \rangle$. -/
def connectedEmb (n : ℕ) (R : Type*) [CommRing R] :
    (Matrix.GeneralLinearGroup (Fin n) R × Rˣ) →* PolarizedGroupElem n R where
  toFun p := ⟨p.1, p.2, 0⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The identity-component embedding `connectedEmb n R` is injective. -/
theorem connectedEmb_injective (n : ℕ) (R : Type*) [CommRing R] :
    Function.Injective (connectedEmb n R) := fun _ _ hpq =>
  Prod.ext (congrArg PolarizedGroupElem.mat hpq) (congrArg PolarizedGroupElem.sim hpq)

/-- Component projection $\mathcal{G}_n(R) \to \mathrm{Multiplicative}(\mathrm{ZMod}\,2)$. -/
def componentHom (n : ℕ) (R : Type*) [CommRing R] :
    PolarizedGroupElem n R →* Multiplicative (ZMod 2) where
  toFun x := Multiplicative.ofAdd x.comp
  map_one' := rfl
  map_mul' x y := by rw [mul_comp, ofAdd_add]

/-- The canonical outer involution $\jmath = \langle 1, 1, 1 \rangle \in \mathcal{G}_n(R)$. -/
def jElem (n : ℕ) (R : Type*) [CommRing R] : PolarizedGroupElem n R := ⟨1, 1, 1⟩

section SplitExactSequenceBasic

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Explicit triple evaluation of `connectedEmb n R`. -/
lemma connectedEmb_apply (p : Matrix.GeneralLinearGroup (Fin n) R × Rˣ) :
    connectedEmb n R p = ⟨p.1, p.2, 0⟩ := rfl

/-- Matrix coordinate of `connectedEmb n R p`. -/
@[simp] lemma connectedEmb_mat (p : Matrix.GeneralLinearGroup (Fin n) R × Rˣ) :
    (connectedEmb n R p).mat = p.1 := rfl

/-- Similitude coordinate of `connectedEmb n R p`. -/
@[simp] lemma connectedEmb_sim (p : Matrix.GeneralLinearGroup (Fin n) R × Rˣ) :
    (connectedEmb n R p).sim = p.2 := rfl

/-- Component coordinate of `connectedEmb n R p` is `0`. -/
@[simp] lemma connectedEmb_comp (p : Matrix.GeneralLinearGroup (Fin n) R × Rˣ) :
    (connectedEmb n R p).comp = 0 := rfl

/-- Evaluation of `componentHom n R x`. -/
lemma componentHom_apply (x : PolarizedGroupElem n R) :
    componentHom n R x = Multiplicative.ofAdd x.comp := rfl

/-- Extracting the additive `ZMod 2` component from `componentHom n R x`. -/
@[scoped simp] lemma toAdd_componentHom (x : PolarizedGroupElem n R) :
    Multiplicative.toAdd (componentHom n R x) = x.comp := rfl

/-- Matrix coordinate of `jElem n R`. -/
@[simp] lemma jElem_mat : (jElem n R).mat = 1 := rfl

/-- Similitude coordinate of `jElem n R`. -/
@[simp] lemma jElem_sim : (jElem n R).sim = 1 := rfl

/-- Component coordinate of `jElem n R`. -/
@[simp] lemma jElem_comp : (jElem n R).comp = 1 := rfl

/-- `jElem n R` is distinct from `1` in `PolarizedGroupElem n R`. -/
theorem jElem_ne_one : jElem n R ≠ 1 := by
  intro h
  have hcomp : (1 : ZMod 2) = 0 := congrArg PolarizedGroupElem.comp h
  exact absurd hcomp (by decide)

/-- The canonical outer element $\jmath$ satisfies $\jmath \cdot \jmath = 1$. -/
@[scoped simp] theorem jElem_mul_jElem : jElem n R * jElem n R = 1 := by
  unfold jElem
  rw [mk_one_mul]
  apply PolarizedGroupElem.ext
  · simp only [map_one, glTranspose_one, inv_one, mul_one, one_mat]
  · exact one_mul 1
  · exact zmod2_one_add_one

/-- Equivalent power formulation $\jmath^2 = 1$. -/
@[scoped simp] theorem jElem_sq : (jElem n R) ^ 2 = 1 := by rw [sq, jElem_mul_jElem]

/-- Because $\jmath^2 = 1$, $\jmath^{-1} = \jmath$. -/
@[scoped simp] theorem jElem_inv : (jElem n R)⁻¹ = jElem n R :=
  inv_eq_of_mul_eq_one_right jElem_mul_jElem

end SplitExactSequenceBasic

/-- `componentHom n R` is surjective onto `Multiplicative (ZMod 2)`. -/
theorem componentHom_surjective (n : ℕ) (R : Type*) [CommRing R] :
    Function.Surjective (componentHom n R) := by
  intro c
  rcases zmod2_eq_zero_or_one (Multiplicative.toAdd c) with hc | hc
  · refine ⟨1, Multiplicative.toAdd.injective ?_⟩
    rw [toAdd_componentHom, one_comp, hc]
  · refine ⟨jElem n R, Multiplicative.toAdd.injective ?_⟩
    rw [toAdd_componentHom, jElem_comp, hc]

/-- Canonical splitting homomorphism $\mathrm{Multiplicative}(\mathrm{ZMod}\,2) \to
\mathcal{G}_n(R)$ sending $0 \mapsto 1$ and $1 \mapsto \jmath$. -/
def jSplitHom (n : ℕ) (R : Type*) [CommRing R] :
    Multiplicative (ZMod 2) →* PolarizedGroupElem n R where
  toFun c := if Multiplicative.toAdd c = 0 then 1 else jElem n R
  map_one' := rfl
  map_mul' c₁ c₂ := by
    rw [toAdd_mul]
    rcases zmod2_eq_zero_or_one (Multiplicative.toAdd c₁) with h₁ | h₁
    · rw [h₁, zero_add]
      rcases zmod2_eq_zero_or_one (Multiplicative.toAdd c₂) with h₂ | h₂
      · rw [h₂]
        exact (mul_one (1 : PolarizedGroupElem n R)).symm
      · rw [h₂]
        exact (one_mul (jElem n R)).symm
    · rw [h₁]
      rcases zmod2_eq_zero_or_one (Multiplicative.toAdd c₂) with h₂ | h₂
      · rw [h₂, add_zero]
        exact (mul_one (jElem n R)).symm
      · rw [h₂, zmod2_one_add_one]
        exact jElem_mul_jElem.symm

/-- Evaluation of `jSplitHom n R` on `ofAdd 0`. -/
lemma jSplitHom_ofAdd_zero {n : ℕ} {R : Type*} [CommRing R] :
    jSplitHom n R (Multiplicative.ofAdd (0 : ZMod 2)) = 1 := rfl

/-- Evaluation of `jSplitHom n R` on `ofAdd 1`. -/
@[simp] lemma jSplitHom_ofAdd_one {n : ℕ} {R : Type*} [CommRing R] :
    jSplitHom n R (Multiplicative.ofAdd (1 : ZMod 2)) = jElem n R := rfl

/-- `jSplitHom n R` is a right inverse (section) of `componentHom n R`. -/
@[simp] theorem componentHom_jSplitHom {n : ℕ} {R : Type*} [CommRing R]
    (c : Multiplicative (ZMod 2)) : componentHom n R (jSplitHom n R c) = c := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_componentHom]
  rcases zmod2_eq_zero_or_one (Multiplicative.toAdd c) with hc | hc
  · have hc0 : c = Multiplicative.ofAdd 0 := Multiplicative.toAdd.injective hc
    rw [hc0, jSplitHom_ofAdd_zero, one_comp, toAdd_ofAdd]
  · have hc1 : c = Multiplicative.ofAdd 1 := Multiplicative.toAdd.injective hc
    rw [hc1, jSplitHom_ofAdd_one, jElem_comp, toAdd_ofAdd]

/-- `jSplitHom n R` is injective. -/
theorem jSplitHom_injective (n : ℕ) (R : Type*) [CommRing R] :
    Function.Injective (jSplitHom n R) :=
  Function.LeftInverse.injective componentHom_jSplitHom

section SplitExactSequence

variable {n : ℕ} {R : Type*} [CommRing R]

/-- `componentHom n R` vanishes on the image of `connectedEmb n R`. -/
@[simp] theorem componentHom_connectedEmb (p : Matrix.GeneralLinearGroup (Fin n) R × Rˣ) :
    componentHom n R (connectedEmb n R p) = 1 := rfl

/-- Exactness (first equivalence): `x ∈ (connectedEmb n R).range ↔ x.comp = 0`. -/
theorem mem_range_connectedEmb_iff_comp_eq_zero (x : PolarizedGroupElem n R) :
    x ∈ (connectedEmb n R).range ↔ x.comp = 0 := by
  constructor
  · rintro ⟨p, rfl⟩
    rfl
  · intro hx
    exact ⟨(x.mat, x.sim), PolarizedGroupElem.ext rfl rfl hx.symm⟩

/-- Exactness (second equivalence): `x.comp = 0 ↔ componentHom n R x = 1`. -/
theorem comp_eq_zero_iff_componentHom_eq_one (x : PolarizedGroupElem n R) :
    x.comp = 0 ↔ componentHom n R x = 1 := by
  constructor
  · intro hx
    rw [componentHom_apply, hx, ofAdd_zero]
  · intro hx
    simpa only [toAdd_componentHom, toAdd_one] using congrArg Multiplicative.toAdd hx

/-- Combined exactness equivalence `x ∈ (connectedEmb n R).range ↔ componentHom n R x = 1`. -/
theorem mem_range_connectedEmb_iff_componentHom_eq_one (x : PolarizedGroupElem n R) :
    x ∈ (connectedEmb n R).range ↔ componentHom n R x = 1 :=
  (mem_range_connectedEmb_iff_comp_eq_zero x).trans (comp_eq_zero_iff_componentHom_eq_one x)

/-- Exactness at the middle term: `(connectedEmb n R).range = (componentHom n R).ker`. -/
theorem range_connectedEmb_eq_ker_componentHom :
    (connectedEmb n R).range = (componentHom n R).ker := by
  ext x
  exact mem_range_connectedEmb_iff_componentHom_eq_one x

/-- Identity-component parameterization: `x.comp = 0 → x = connectedEmb n R (x.mat, x.sim)`. -/
theorem eq_connectedEmb_of_comp_zero {x : PolarizedGroupElem n R} (hx : x.comp = 0) :
    x = connectedEmb n R (x.mat, x.sim) :=
  PolarizedGroupElem.ext rfl rfl hx

/-- Odd-coset decomposition: `x.comp = 1 → x = connectedEmb n R (x.mat, x.sim) * jElem n R`. -/
theorem eq_connectedEmb_mul_jElem_of_comp_one {x : PolarizedGroupElem n R} (hx : x.comp = 1) :
    x = connectedEmb n R (x.mat, x.sim) * jElem n R :=
  PolarizedGroupElem.ext (mul_one x.mat).symm (mul_one x.sim).symm hx

/-- Universal semidirect factorization of every element `x : PolarizedGroupElem n R`. -/
theorem coset_decomposition (x : PolarizedGroupElem n R) :
    x = connectedEmb n R (x.mat, x.sim) * jSplitHom n R (componentHom n R x) := by
  rcases zmod2_eq_zero_or_one x.comp with hx | hx
  · rw [componentHom_apply, hx, jSplitHom_ofAdd_zero, mul_one]
    exact eq_connectedEmb_of_comp_zero hx
  · rw [componentHom_apply, hx, jSplitHom_ofAdd_one]
    exact eq_connectedEmb_mul_jElem_of_comp_one hx

/-- **The Clozel–Harris–Taylor §1.1 Defining Conjugation Relation**:
$\jmath \cdot (g, \mu) \cdot \jmath^{-1} = (\mu (g^{\mathsf{T}})^{-1}, \mu)$. -/
theorem jElem_conj_connectedEmb (g : Matrix.GeneralLinearGroup (Fin n) R) (μ : Rˣ) :
    jElem n R * connectedEmb n R (g, μ) * (jElem n R)⁻¹ =
      connectedEmb n R
        (Units.map (Matrix.scalar (Fin n)).toMonoidHom μ * (glTranspose g)⁻¹, μ) := by
  rw [jElem_inv, jElem, connectedEmb_apply, mk_one_mul]
  dsimp only
  rw [one_mul, one_mul, add_zero, mk_one_mul]
  apply PolarizedGroupElem.ext
  · simp only [map_one, glTranspose_one, inv_one, mul_one, connectedEmb_mat]
  · simp only [mul_one, connectedEmb_sim]
  · exact zmod2_one_add_one

end SplitExactSequence

section OddCosetCalculus

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Auxiliary cancellation $a^{-1} (a^{-1} J^{\mathsf{T}})^{-\mathsf{T}} = J^{-1}$ in `GL_n(R)`. -/
lemma oddCoset_inv_cancel_mat (J : Matrix.GeneralLinearGroup (Fin n) R) (a : Rˣ) :
    Units.map (Matrix.scalar (Fin n)).toMonoidHom a⁻¹ *
        (glTranspose (Units.map (Matrix.scalar (Fin n)).toMonoidHom a⁻¹ * glTranspose J))⁻¹ =
      J⁻¹ := by
  rw [glTranspose_mul, glTranspose_glTranspose, glTranspose_scalar, mul_inv_rev]
  rw [← mul_assoc, ← map_inv, inv_inv, ← map_mul, inv_mul_cancel, map_one, one_mul]

/-- **Odd-Coset Conjugation Formula**:
conjugating $\langle g, \mu, 0 \rangle$ by any odd-coset element $\langle J, a, 1 \rangle$ yields
$\langle \mu J (g^{\mathsf{T}})^{-1} J^{-1}, \mu, 0 \rangle$, independent of $a \in R^\times$. -/
theorem oddCoset_conj_mk (J g : Matrix.GeneralLinearGroup (Fin n) R) (a μ : Rˣ) :
    (⟨J, a, 1⟩ : PolarizedGroupElem n R) * ⟨g, μ, 0⟩ * (⟨J, a, 1⟩ : PolarizedGroupElem n R)⁻¹ =
      ⟨Units.map (Matrix.scalar (Fin n)).toMonoidHom μ * J * (glTranspose g)⁻¹ * J⁻¹, μ, 0⟩ := by
  rw [mk_one_inv, mk_one_mul]
  dsimp only
  rw [add_zero, mk_one_mul]
  apply PolarizedGroupElem.ext
  · dsimp only
    rw [oddCoset_inv_cancel_mat J a]
    calc
      J * (Units.map (Matrix.scalar (Fin n)).toMonoidHom μ * (glTranspose g)⁻¹) * J⁻¹
        = (J * Units.map (Matrix.scalar (Fin n)).toMonoidHom μ) * (glTranspose g)⁻¹ * J⁻¹ := by
          simp only [mul_assoc]
      _ = Units.map (Matrix.scalar (Fin n)).toMonoidHom μ * J * (glTranspose g)⁻¹ * J⁻¹ := by
          rw [← scalar_mul_comm μ J]
  · dsimp only
    rw [mul_comm a μ, mul_assoc, mul_inv_cancel, mul_one]
  · exact zmod2_one_add_one

/-- Odd-coset conjugation on $\mathcal{G}_n^0(R)$ is independent of the `sim` coordinate `a`. -/
theorem oddCoset_conj_indep_sim (J g : Matrix.GeneralLinearGroup (Fin n) R) (a b μ : Rˣ) :
    (⟨J, a, 1⟩ : PolarizedGroupElem n R) * ⟨g, μ, 0⟩ * (⟨J, a, 1⟩ : PolarizedGroupElem n R)⁻¹ =
      (⟨J, b, 1⟩ : PolarizedGroupElem n R) * ⟨g, μ, 0⟩ *
        (⟨J, b, 1⟩ : PolarizedGroupElem n R)⁻¹ := by
  rw [oddCoset_conj_mk, oddCoset_conj_mk]

/-- Coordinate-free odd-coset conjugation formula for any `c` with `c.comp = 1`. -/
theorem conj_connectedEmb_of_comp_one {c : PolarizedGroupElem n R} (hc : c.comp = 1)
    (g : Matrix.GeneralLinearGroup (Fin n) R) (μ : Rˣ) :
    c * connectedEmb n R (g, μ) * c⁻¹ =
      connectedEmb n R
        (Units.map (Matrix.scalar (Fin n)).toMonoidHom μ * c.mat * (glTranspose g)⁻¹ * c.mat⁻¹,
          μ) := by
  have hc_eq : c = ⟨c.mat, c.sim, 1⟩ := PolarizedGroupElem.ext rfl rfl hc
  conv_lhs => rw [hc_eq]
  exact oddCoset_conj_mk c.mat g c.sim μ

/-- **Similitude Centralizer Duality**:
$\langle g, \mu, 0 \rangle$ commutes with $\langle J, a, 1 \rangle$ if and only if
$g J g^{\mathsf{T}} = \mu J$. -/
theorem commute_oddCoset_iff (J g : Matrix.GeneralLinearGroup (Fin n) R) (a μ : Rˣ) :
    Commute (⟨J, a, 1⟩ : PolarizedGroupElem n R) ⟨g, μ, 0⟩ ↔
      (g : Matrix (Fin n) (Fin n) R) * (J : Matrix (Fin n) (Fin n) R) *
        (g : Matrix (Fin n) (Fin n) R).transpose =
        (μ : R) • (J : Matrix (Fin n) (Fin n) R) := by
  rw [Commute, SemiconjBy]
  constructor
  · intro hcomm
    have hconj : (⟨J, a, 1⟩ : PolarizedGroupElem n R) * ⟨g, μ, 0⟩ *
        (⟨J, a, 1⟩ : PolarizedGroupElem n R)⁻¹ = ⟨g, μ, 0⟩ := by
      rw [hcomm, mul_assoc, mul_inv_cancel, mul_one]
    rw [oddCoset_conj_mk] at hconj
    have hmat :
        Units.map (Matrix.scalar (Fin n)).toMonoidHom μ * J * (glTranspose g)⁻¹ * J⁻¹ = g :=
      congrArg PolarizedGroupElem.mat hconj
    have hmat2 : g * J * glTranspose g = Units.map (Matrix.scalar (Fin n)).toMonoidHom μ * J := by
      calc
        g * J * glTranspose g
          = Units.map (Matrix.scalar (Fin n)).toMonoidHom μ * J * (glTranspose g)⁻¹ * J⁻¹ *
              J * glTranspose g := by rw [hmat]
        _ = Units.map (Matrix.scalar (Fin n)).toMonoidHom μ * J := by
            simp only [mul_assoc, inv_mul_cancel, mul_one]
    have hval := congrArg Units.val hmat2
    rw [Units.val_mul, Units.val_mul, val_glTranspose, val_scalar_mul_mat] at hval
    exact hval
  · intro hsim
    have hgl : g * J * glTranspose g = Units.map (Matrix.scalar (Fin n)).toMonoidHom μ * J := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, val_glTranspose, val_scalar_mul_mat]
      exact hsim
    have hmat :
        Units.map (Matrix.scalar (Fin n)).toMonoidHom μ * J * (glTranspose g)⁻¹ * J⁻¹ = g := by
      rw [← hgl]
      simp only [mul_assoc, mul_inv_cancel, mul_one]
    have hconj : (⟨J, a, 1⟩ : PolarizedGroupElem n R) * ⟨g, μ, 0⟩ *
        (⟨J, a, 1⟩ : PolarizedGroupElem n R)⁻¹ = ⟨g, μ, 0⟩ := by rw [oddCoset_conj_mk, hmat]
    calc
      (⟨J, a, 1⟩ : PolarizedGroupElem n R) * ⟨g, μ, 0⟩
        = (⟨J, a, 1⟩ : PolarizedGroupElem n R) * ⟨g, μ, 0⟩ *
            (⟨J, a, 1⟩ : PolarizedGroupElem n R)⁻¹ * ⟨J, a, 1⟩ := by
          rw [mul_assoc, inv_mul_cancel, mul_one]
      _ = (⟨g, μ, 0⟩ : PolarizedGroupElem n R) * ⟨J, a, 1⟩ := by rw [hconj]

/-- **Odd-Coset Square Formula**:
$\langle J, a, 1 \rangle^2 = \langle a J (J^{\mathsf{T}})^{-1}, a^2, 0 \rangle$. -/
theorem oddCoset_sq_mk (J : Matrix.GeneralLinearGroup (Fin n) R) (a : Rˣ) :
    (⟨J, a, 1⟩ : PolarizedGroupElem n R) ^ 2 =
      ⟨Units.map (Matrix.scalar (Fin n)).toMonoidHom a * J * (glTranspose J)⁻¹, a ^ 2, 0⟩ := by
  rw [sq, mk_one_mul]
  apply PolarizedGroupElem.ext
  · dsimp only
    rw [← mul_assoc, scalar_mul_comm a J]
  · dsimp only
    rw [← sq]
  · exact zmod2_one_add_one

/-- Coordinate-free odd-coset square formula for any `x` with `x.comp = 1`. -/
theorem sq_of_comp_one {x : PolarizedGroupElem n R} (hx : x.comp = 1) :
    x ^ 2 =
      ⟨Units.map (Matrix.scalar (Fin n)).toMonoidHom x.sim * x.mat * (glTranspose x.mat)⁻¹,
        x.sim ^ 2, 0⟩ := by
  have hx_eq : x = ⟨x.mat, x.sim, 1⟩ := PolarizedGroupElem.ext rfl rfl hx
  conv_lhs => rw [hx_eq]
  exact oddCoset_sq_mk x.mat x.sim

/-- **Characterization of Odd-Coset Involutions**:
$\langle J, a, 1 \rangle^2 = 1$ if and only if $J^{\mathsf{T}} = a \cdot J$ and $a^2 = 1$. -/
theorem oddCoset_sq_eq_one_iff (J : Matrix.GeneralLinearGroup (Fin n) R) (a : Rˣ) :
    (⟨J, a, 1⟩ : PolarizedGroupElem n R) ^ 2 = 1 ↔
      J.1.transpose = (a : R) • J.1 ∧ a ^ 2 = 1 := by
  rw [oddCoset_sq_mk]
  constructor
  · intro h
    have hmat :
        Units.map (Matrix.scalar (Fin n)).toMonoidHom a * J * (glTranspose J)⁻¹ = 1 :=
      congrArg PolarizedGroupElem.mat h
    have hval := congrArg Units.val (mul_inv_eq_one.mp hmat).symm
    rw [val_glTranspose, val_scalar_mul_mat] at hval
    exact ⟨hval, congrArg PolarizedGroupElem.sim h⟩
  · rintro ⟨htrans, hsim⟩
    apply PolarizedGroupElem.ext
    · dsimp only
      rw [one_mat, mul_inv_eq_one]
      apply Units.ext
      rw [val_glTranspose, val_scalar_mul_mat]
      exact htrans.symm
    · exact hsim
    · rfl

/-- Coordinate-free involution criterion for any odd-coset element `x` (`x.comp = 1`). -/
theorem sq_eq_one_iff_of_comp_one {x : PolarizedGroupElem n R} (hx : x.comp = 1) :
    x ^ 2 = 1 ↔ (x.mat).1.transpose = (x.sim : R) • (x.mat).1 ∧ x.sim ^ 2 = 1 := by
  have hx_eq : x = ⟨x.mat, x.sim, 1⟩ := PolarizedGroupElem.ext rfl rfl hx
  conv_lhs => rw [hx_eq]
  exact oddCoset_sq_eq_one_iff x.mat x.sim

/-- Predicate asserting that `x : PolarizedGroupElem n R` is an odd-coset involution
(`x.comp = 1` and `x ^ 2 = 1`). -/
def IsOddCosetInvolution (x : PolarizedGroupElem n R) : Prop := x.comp = 1 ∧ x ^ 2 = 1

/-- Unfolding characterization of `IsOddCosetInvolution` on `⟨J, a, 1⟩`. -/
theorem isOddCosetInvolution_mk_one_iff (J : Matrix.GeneralLinearGroup (Fin n) R) (a : Rˣ) :
    IsOddCosetInvolution (⟨J, a, 1⟩ : PolarizedGroupElem n R) ↔
      J.1.transpose = (a : R) • J.1 ∧ a ^ 2 = 1 := by
  unfold IsOddCosetInvolution
  simp only [true_and]
  exact oddCoset_sq_eq_one_iff J a

end OddCosetCalculus

/-- `jElem n R` is an odd-coset involution for every `n` and `R`. -/
theorem isOddCosetInvolution_jElem (n : ℕ) (R : Type*) [CommRing R] :
    IsOddCosetInvolution (jElem n R) := ⟨jElem_comp, jElem_sq⟩

/-- Parity sign map $\mathrm{ZMod}\,2 \to R^\times$ sending $0 \mapsto 1$ and $1 \mapsto -1$. -/
def paritySign (R : Type*) [CommRing R] (c : ZMod 2) : Rˣ := if c = 0 then 1 else -1

/-- `paritySign R` sends `0` to `1`. -/
@[simp] lemma paritySign_zero {R : Type*} [CommRing R] : paritySign R 0 = 1 := rfl

/-- `paritySign R` sends `1` to `-1`. -/
@[simp] lemma paritySign_one {R : Type*} [CommRing R] : paritySign R 1 = -1 := rfl

/-- `paritySign R` converts addition in `ZMod 2` into multiplication in `Rˣ`. -/
lemma paritySign_add {R : Type*} [CommRing R] (c₁ c₂ : ZMod 2) :
    paritySign R (c₁ + c₂) = paritySign R c₁ * paritySign R c₂ := by
  rcases zmod2_eq_zero_or_one c₁ with h₁ | h₁
  · rw [h₁, zero_add, paritySign_zero, one_mul]
  · rcases zmod2_eq_zero_or_one c₂ with h₂ | h₂
    · rw [h₁, h₂, add_zero, paritySign_zero, mul_one]
    · rw [h₁, h₂, zmod2_one_add_one, paritySign_zero, paritySign_one, neg_mul_neg, one_mul]

/-- **The Exact Clozel–Harris–Taylor Multiplier Character**
$\nu : \mathcal{G}_n(R) \to R^\times$ (CHT 2008, §1.1, p. 7), defined by
`x ↦ (if x.comp = 0 then 1 else -1) * x.sim`, with $\nu(g, \mu) = \mu$ and $\nu(\jmath) = -1$. -/
def multiplierHom (n : ℕ) (R : Type*) [CommRing R] : PolarizedGroupElem n R →* Rˣ where
  toFun x := (if x.comp = 0 then (1 : Rˣ) else -1) * x.sim
  map_one' := one_mul 1
  map_mul' x y := by
    change paritySign R (x * y).comp * (x * y).sim =
      (paritySign R x.comp * x.sim) * (paritySign R y.comp * y.sim)
    rw [mul_comp, mul_sim, paritySign_add]
    exact mul_mul_mul_comm (paritySign R x.comp) (paritySign R y.comp) x.sim y.sim

/-- `multiplierHom n R` is surjective onto `Rˣ` for every `n` and `R`. -/
theorem multiplierHom_surjective (n : ℕ) (R : Type*) [CommRing R] :
    Function.Surjective (multiplierHom n R) :=
  fun μ => ⟨connectedEmb n R (1, μ), one_mul μ⟩

section MultiplierCharacter

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Explicit formula for `multiplierHom n R x`. -/
lemma multiplierHom_apply (x : PolarizedGroupElem n R) :
    multiplierHom n R x = (if x.comp = 0 then (1 : Rˣ) else -1) * x.sim := rfl

/-- On `connectedEmb n R p`, `multiplierHom` evaluates to `p.2`. -/
@[simp] theorem multiplierHom_connectedEmb (p : Matrix.GeneralLinearGroup (Fin n) R × Rˣ) :
    multiplierHom n R (connectedEmb n R p) = p.2 := one_mul p.2

/-- On an explicit identity-component triple `⟨g, μ, 0⟩`, `multiplierHom` evaluates to `μ`. -/
@[simp] theorem multiplierHom_mk_zero (g : Matrix.GeneralLinearGroup (Fin n) R) (μ : Rˣ) :
    multiplierHom n R ⟨g, μ, 0⟩ = μ := one_mul μ

/-- **Critical CHT Normalization**: `multiplierHom n R (jElem n R) = -1`. -/
@[simp] theorem multiplierHom_jElem : multiplierHom n R (jElem n R) = -1 := mul_one (-1)

/-- On any odd-coset triple `⟨J, a, 1⟩`, `multiplierHom n R ⟨J, a, 1⟩ = -a`. -/
@[simp] theorem multiplierHom_mk_one (J : Matrix.GeneralLinearGroup (Fin n) R) (a : Rˣ) :
    multiplierHom n R ⟨J, a, 1⟩ = -a := neg_one_mul a

/-- Evaluation of `multiplierHom` when `x.comp = 0`. -/
theorem multiplierHom_of_comp_zero {x : PolarizedGroupElem n R} (hx : x.comp = 0) :
    multiplierHom n R x = x.sim := by simp [multiplierHom_apply, hx]

/-- Evaluation of `multiplierHom` when `x.comp = 1`. -/
theorem multiplierHom_of_comp_one {x : PolarizedGroupElem n R} (hx : x.comp = 1) :
    multiplierHom n R x = -x.sim := by simp [multiplierHom_apply, hx]

/-- Recovering `x.sim` from `multiplierHom n R x` when `x.comp = 1`. -/
theorem sim_eq_neg_multiplierHom_of_comp_one {x : PolarizedGroupElem n R} (hx : x.comp = 1) :
    x.sim = -multiplierHom n R x := by rw [multiplierHom_of_comp_one hx, neg_neg]

/-- For any element `x` satisfying `x ^ 2 = 1`, its CHT multiplier squares to `1` in `Rˣ`. -/
theorem multiplierHom_sq_eq_one_of_sq_eq_one {x : PolarizedGroupElem n R} (hsq : x ^ 2 = 1) :
    multiplierHom n R x ^ 2 = 1 := by rw [← map_pow, hsq, map_one]

/-- **Clozel–Harris–Taylor Lemma 2.1.1 Transpose-Multiplier Identity**:
for any odd-coset involution `x` (`x.comp = 1` and `x ^ 2 = 1`), $J^{\mathsf{T}} = -\nu(x) J$. -/
theorem transpose_mat_eq_neg_multiplierHom_smul {x : PolarizedGroupElem n R}
    (hx : x.comp = 1) (hsq : x ^ 2 = 1) :
    (x.mat).1.transpose = -((multiplierHom n R x : Rˣ) : R) • (x.mat).1 := by
  have hinv := (sq_eq_one_iff_of_comp_one hx).mp hsq
  have hsim : (x.sim : R) = -((multiplierHom n R x : Rˣ) : R) := by
    rw [sim_eq_neg_multiplierHom_of_comp_one hx, Units.val_neg]
  rw [hinv.1, hsim, neg_smul]

/-- Equivalence characterizing odd-coset involutions directly in terms of `multiplierHom`. -/
theorem oddCoset_involution_iff_multiplierHom {x : PolarizedGroupElem n R} (hx : x.comp = 1) :
    x ^ 2 = 1 ↔
      (x.mat).1.transpose = -((multiplierHom n R x : Rˣ) : R) • (x.mat).1 ∧
        multiplierHom n R x ^ 2 = 1 := by
  rw [sq_eq_one_iff_of_comp_one hx]
  have hsim_val : (x.sim : R) = -((multiplierHom n R x : Rˣ) : R) := by
    rw [sim_eq_neg_multiplierHom_of_comp_one hx, Units.val_neg]
  have hsim_sq : x.sim ^ 2 = multiplierHom n R x ^ 2 := by
    rw [sim_eq_neg_multiplierHom_of_comp_one hx, neg_sq]
  rw [hsim_val, neg_smul, hsim_sq]

/-- Orthogonal sign case ($\nu(x) = -1 \implies J^{\mathsf{T}} = J$). -/
theorem transpose_mat_eq_of_multiplierHom_eq_neg_one {x : PolarizedGroupElem n R}
    (hx : x.comp = 1) (hsq : x ^ 2 = 1) (hν : multiplierHom n R x = -1) :
    (x.mat).1.transpose = (x.mat).1 := by
  rw [transpose_mat_eq_neg_multiplierHom_smul hx hsq, hν, Units.val_neg, Units.val_one, neg_neg,
    one_smul]

/-- Symplectic sign case ($\nu(x) = +1 \implies J^{\mathsf{T}} = -J$). -/
theorem transpose_mat_eq_neg_of_multiplierHom_eq_one {x : PolarizedGroupElem n R}
    (hx : x.comp = 1) (hsq : x ^ 2 = 1) (hν : multiplierHom n R x = 1) :
    (x.mat).1.transpose = -(x.mat).1 := by
  rw [transpose_mat_eq_neg_multiplierHom_smul hx hsq, hν, Units.val_one, neg_one_smul]

/-- **Sign Dichotomy over Integral Domains**:
over any integral domain `R`, every involution `x` has `multiplierHom = 1` or `-1`. -/
theorem multiplierHom_eq_one_or_neg_one_of_sq_eq_one [IsDomain R]
    {x : PolarizedGroupElem n R} (hsq : x ^ 2 = 1) :
    multiplierHom n R x = 1 ∨ multiplierHom n R x = -1 := by
  have hr : ((multiplierHom n R x : Rˣ) : R) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, multiplierHom_sq_eq_one_of_sq_eq_one hsq, Units.val_one]
  rcases sq_eq_one_iff.mp hr with hpos | hneg
  · exact Or.inl (Units.ext hpos)
  · right
    apply Units.ext
    rw [Units.val_neg, Units.val_one]
    exact hneg

/-- Over an integral domain `R`, any odd-coset involution defines either a skew-symmetric matrix
with $\nu(x) = 1$ or a symmetric matrix with $\nu(x) = -1$. -/
theorem oddCoset_involution_skew_or_symm_of_isDomain [IsDomain R]
    {x : PolarizedGroupElem n R} (hx : x.comp = 1) (hsq : x ^ 2 = 1) :
    (multiplierHom n R x = 1 ∧ (x.mat).1.transpose = -(x.mat).1) ∨
      (multiplierHom n R x = -1 ∧ (x.mat).1.transpose = (x.mat).1) :=
  (multiplierHom_eq_one_or_neg_one_of_sq_eq_one hsq).imp
    (fun hpos => ⟨hpos, transpose_mat_eq_neg_of_multiplierHom_eq_one hx hsq hpos⟩)
    (fun hneg => ⟨hneg, transpose_mat_eq_of_multiplierHom_eq_neg_one hx hsq hneg⟩)

end MultiplierCharacter

section OddDimensionRigidity

variable {n : ℕ} {R : Type*} [CommRing R]

/-- **Universal Determinant Power Identity**:
for any commutative ring `R`, $n \in \mathbb{N}$, and odd-coset involution `x`,
`(-multiplierHom n R x) ^ n = 1` in `Rˣ`. -/
theorem neg_multiplierHom_pow_eq_one_of_oddCoset_involution
    {x : PolarizedGroupElem n R} (hx : x.comp = 1) (hsq : x ^ 2 = 1) :
    (-multiplierHom n R x) ^ n = 1 := by
  have htrans : (x.mat).1.transpose = (((-multiplierHom n R x : Rˣ) : R)) • (x.mat).1 := by
    rw [Units.val_neg, transpose_mat_eq_neg_multiplierHom_smul hx hsq]
  have hdet_r :
      (x.mat).1.det = (((-multiplierHom n R x : Rˣ) : R)) ^ n * (x.mat).1.det := by
    calc
      (x.mat).1.det = ((x.mat).1.transpose).det := (Matrix.det_transpose (x.mat).1).symm
      _ = ((((-multiplierHom n R x : Rˣ) : R)) • (x.mat).1).det := by rw [htrans]
      _ = (((-multiplierHom n R x : Rˣ) : R)) ^ n * (x.mat).1.det := by
        rw [Matrix.det_smul, Fintype.card_fin]
  have hdet_u :
      (-multiplierHom n R x) ^ n * Matrix.GeneralLinearGroup.det x.mat =
        1 * Matrix.GeneralLinearGroup.det x.mat := by
    rw [one_mul]
    apply Units.ext
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Matrix.GeneralLinearGroup.val_det_apply]
    exact hdet_r.symm
  exact mul_right_cancel hdet_u

/-- **General CommRing Odd-Dimension Multiplier Rigidity**:
if `Odd n`, then EVERY odd-coset involution `x : PolarizedGroupElem n R` over ANY commutative
ring `R` satisfies `multiplierHom n R x = -1`. -/
theorem multiplierHom_eq_neg_one_of_odd (hn : Odd n)
    {x : PolarizedGroupElem n R} (hx : x.comp = 1) (hsq : x ^ 2 = 1) :
    multiplierHom n R x = -1 := by
  have hpow : (-multiplierHom n R x) ^ n = 1 :=
    neg_multiplierHom_pow_eq_one_of_oddCoset_involution hx hsq
  have hsq_neg : (-multiplierHom n R x) ^ 2 = 1 := by
    rw [neg_sq]
    exact multiplierHom_sq_eq_one_of_sq_eq_one hsq
  rcases hn with ⟨k, rfl⟩
  have hneg_eq_one : -multiplierHom (2 * k + 1) R x = 1 := by
    calc
      -multiplierHom (2 * k + 1) R x
        = ((-multiplierHom (2 * k + 1) R x) ^ 2) ^ k * (-multiplierHom (2 * k + 1) R x) := by
          rw [hsq_neg, one_pow, one_mul]
      _ = (-multiplierHom (2 * k + 1) R x) ^ (2 * k + 1) := by rw [← pow_mul, ← pow_succ]
      _ = 1 := hpow
  exact neg_eq_iff_eq_neg.mp hneg_eq_one

/-- When `Odd n`, every odd-coset involution has `x.sim = 1`. -/
theorem sim_eq_one_of_odd (hn : Odd n)
    {x : PolarizedGroupElem n R} (hx : x.comp = 1) (hsq : x ^ 2 = 1) : x.sim = 1 := by
  rw [sim_eq_neg_multiplierHom_of_comp_one hx, multiplierHom_eq_neg_one_of_odd hn hx hsq, neg_neg]

/-- When `Odd n`, every odd-coset involution has symmetric matrix
`(x.mat).1.transpose = (x.mat).1`. -/
theorem transpose_mat_eq_of_odd (hn : Odd n)
    {x : PolarizedGroupElem n R} (hx : x.comp = 1) (hsq : x ^ 2 = 1) :
    (x.mat).1.transpose = (x.mat).1 :=
  transpose_mat_eq_of_multiplierHom_eq_neg_one hx hsq
    (multiplierHom_eq_neg_one_of_odd hn hx hsq)

/-- In any commutative ring `R` with `(2 : R) ≠ 0`, `(1 : Rˣ) ≠ -1`. -/
lemma units_one_ne_neg_one_of_two_ne_zero (h2 : (2 : R) ≠ 0) : (1 : Rˣ) ≠ -1 := by
  intro heq
  have hval : (1 : R) = -1 := by
    simpa only [Units.val_one, Units.val_neg] using congrArg Units.val heq
  have htwo : (2 : R) = 0 := by
    calc
      (2 : R) = 1 + 1 := one_add_one_eq_two.symm
      _ = -1 + 1 := by
        conv_lhs =>
          lhs
          rw [hval]
      _ = 0 := neg_add_cancel 1
  exact h2 htwo

/-- When `Odd n` and `(2 : R) ≠ 0`, no odd-coset involution can have multiplier `+1`. -/
theorem multiplierHom_ne_one_of_odd (h2 : (2 : R) ≠ 0) (hn : Odd n)
    {x : PolarizedGroupElem n R} (hx : x.comp = 1) (hsq : x ^ 2 = 1) :
    multiplierHom n R x ≠ 1 := by
  rw [multiplierHom_eq_neg_one_of_odd hn hx hsq]
  exact (units_one_ne_neg_one_of_two_ne_zero h2).symm

/-- Nonexistence of symplectic-sign (`multiplierHom = 1`) odd-coset involutions in odd dimension
whenever `(2 : R) ≠ 0`. -/
theorem not_exists_oddCoset_involution_multiplierHom_one_of_odd
    (h2 : (2 : R) ≠ 0) (hn : Odd n) :
    ¬ ∃ x : PolarizedGroupElem n R, x.comp = 1 ∧ x ^ 2 = 1 ∧ multiplierHom n R x = 1 := by
  rintro ⟨x, hx, hsq, hν⟩
  exact multiplierHom_ne_one_of_odd h2 hn hx hsq hν

/-- **CHT Odd-Dimension Involution Sign Rigidity Theorem**:
over any commutative ring `R` (in particular any integral domain) with `(2 : R) ≠ 0`, if `Odd n`
and `x` has `x.comp = 1` and `x ^ 2 = 1`, then `multiplierHom n R x = -1 ≠ 1`,
`(x.mat).1.transpose = (x.mat).1`, and `x.sim = 1`. -/
theorem cht_odd_dimension_involution_rigidity (h2 : (2 : R) ≠ 0) (hn : Odd n)
    {x : PolarizedGroupElem n R} (hx : x.comp = 1) (hsq : x ^ 2 = 1) :
    multiplierHom n R x = -1 ∧ multiplierHom n R x ≠ 1 ∧
      (x.mat).1.transpose = (x.mat).1 ∧ x.sim = 1 :=
  ⟨multiplierHom_eq_neg_one_of_odd hn hx hsq, multiplierHom_ne_one_of_odd h2 hn hx hsq,
    transpose_mat_eq_of_odd hn hx hsq, sim_eq_one_of_odd hn hx hsq⟩

end OddDimensionRigidity

section OddDimensionRigidityField

/-- **CHT Odd-Dimension Involution Sign Rigidity Theorem (Field Form)**:
over any field `K` with `(2 : K) ≠ 0`, if `Odd n` and `x` satisfies `x.comp = 1` and `x ^ 2 = 1`,
then `multiplierHom n K x = -1 ≠ 1`, `(x.mat).1.transpose = (x.mat).1`, and `x.sim = 1`. -/
theorem cht_odd_dimension_involution_rigidity_field {n : ℕ} {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (hn : Odd n) {x : PolarizedGroupElem n K}
    (hx : x.comp = 1) (hsq : x ^ 2 = 1) :
    multiplierHom n K x = -1 ∧ multiplierHom n K x ≠ 1 ∧
      (x.mat).1.transpose = (x.mat).1 ∧ x.sim = 1 :=
  cht_odd_dimension_involution_rigidity h2 hn hx hsq

end OddDimensionRigidityField

section Functoriality

variable {n : ℕ} {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

private lemma map_gl_scalar_units (f : R →+* S) (u : Rˣ) :
    Matrix.GeneralLinearGroup.map f (Units.map (Matrix.scalar (Fin n)).toMonoidHom u) =
      Units.map (Matrix.scalar (Fin n)).toMonoidHom (Units.map f.toMonoidHom u) :=
  Matrix.GeneralLinearGroup.map_scalar f u

/-- **Functoriality of $\mathcal{G}_n$**:
every ring homomorphism `f : R →+* S` induces a group homomorphism
`mapRingHom n f : PolarizedGroupElem n R →* PolarizedGroupElem n S`. -/
def mapRingHom (n : ℕ) (f : R →+* S) :
    PolarizedGroupElem n R →* PolarizedGroupElem n S where
  toFun x := ⟨Matrix.GeneralLinearGroup.map f x.mat, Units.map f.toMonoidHom x.sim, x.comp⟩
  map_one' :=
    PolarizedGroupElem.ext (map_one (Matrix.GeneralLinearGroup.map f))
      (map_one (Units.map f.toMonoidHom)) rfl
  map_mul' x y := by
    apply PolarizedGroupElem.ext
    · rcases zmod2_eq_zero_or_one x.comp with hx | hx
      · rw [mul_mat_of_comp_zero hx]
        have hfx : (⟨Matrix.GeneralLinearGroup.map f x.mat,
            Units.map f.toMonoidHom x.sim, x.comp⟩ : PolarizedGroupElem n S).comp = 0 := hx
        rw [mul_mat_of_comp_zero hfx]
        exact map_mul (Matrix.GeneralLinearGroup.map f) x.mat y.mat
      · rw [mul_mat_of_comp_one hx]
        have hfx : (⟨Matrix.GeneralLinearGroup.map f x.mat,
            Units.map f.toMonoidHom x.sim, x.comp⟩ : PolarizedGroupElem n S).comp = 1 := hx
        rw [mul_mat_of_comp_one hfx]
        dsimp only
        rw [map_mul, map_mul, map_inv, map_glTranspose, map_gl_scalar_units]
    · simp only [mul_sim, map_mul]
    · simp only [mul_comp]

/-- Matrix coordinate of `mapRingHom n f x`. -/
@[simp] lemma mapRingHom_mat (f : R →+* S) (x : PolarizedGroupElem n R) :
    (mapRingHom n f x).mat = Matrix.GeneralLinearGroup.map f x.mat := rfl

/-- Similitude coordinate of `mapRingHom n f x`. -/
@[simp] lemma mapRingHom_sim (f : R →+* S) (x : PolarizedGroupElem n R) :
    (mapRingHom n f x).sim = Units.map f.toMonoidHom x.sim := rfl

/-- Component coordinate of `mapRingHom n f x` is unchanged. -/
@[simp] lemma mapRingHom_comp (f : R →+* S) (x : PolarizedGroupElem n R) :
    (mapRingHom n f x).comp = x.comp := rfl

/-- Functoriality identity law `mapRingHom n (RingHom.id R) = MonoidHom.id _`. -/
@[simp] theorem mapRingHom_id :
    mapRingHom n (RingHom.id R) = MonoidHom.id (PolarizedGroupElem n R) := by
  ext x : 1
  apply PolarizedGroupElem.ext
  · simp only [mapRingHom_mat, Matrix.GeneralLinearGroup.map_id, MonoidHom.id_apply]
  · ext
    rfl
  · rfl

/-- Functoriality composition law along `g.comp f`. -/
theorem mapRingHom_comp_ringHom (g : S →+* T) (f : R →+* S) :
    mapRingHom n (g.comp f) = (mapRingHom n g).comp (mapRingHom n f) := by
  ext x : 1
  apply PolarizedGroupElem.ext
  · rfl
  · ext
    rfl
  · rfl

/-- `mapRingHom n f` commutes with `connectedEmb`. -/
@[simp] theorem mapRingHom_connectedEmb (f : R →+* S)
    (p : Matrix.GeneralLinearGroup (Fin n) R × Rˣ) :
    mapRingHom n f (connectedEmb n R p) =
      connectedEmb n S (Matrix.GeneralLinearGroup.map f p.1, Units.map f.toMonoidHom p.2) := rfl

/-- `mapRingHom n f` sends `jElem n R` to `jElem n S`. -/
@[simp] theorem mapRingHom_jElem (f : R →+* S) : mapRingHom n f (jElem n R) = jElem n S :=
  PolarizedGroupElem.ext (map_one (Matrix.GeneralLinearGroup.map f))
    (map_one (Units.map f.toMonoidHom)) rfl

/-- `componentHom` is invariant under `mapRingHom n f`. -/
@[simp] theorem componentHom_mapRingHom (f : R →+* S) (x : PolarizedGroupElem n R) :
    componentHom n S (mapRingHom n f x) = componentHom n R x := rfl

/-- `multiplierHom` commutes naturally with `mapRingHom n f`. -/
@[simp] theorem multiplierHom_mapRingHom (f : R →+* S) (x : PolarizedGroupElem n R) :
    multiplierHom n S (mapRingHom n f x) =
      Units.map f.toMonoidHom (multiplierHom n R x) := by
  rcases zmod2_eq_zero_or_one x.comp with hx | hx
  · have hfx : (mapRingHom n f x).comp = 0 := hx
    rw [multiplierHom_of_comp_zero hx, multiplierHom_of_comp_zero hfx, mapRingHom_sim]
  · have hfx : (mapRingHom n f x).comp = 1 := hx
    rw [multiplierHom_of_comp_one hx, multiplierHom_of_comp_one hfx, mapRingHom_sim]
    ext
    exact (map_neg f (x.sim : R)).symm

/-- Odd-coset involutions push forward along any ring homomorphism. -/
theorem IsOddCosetInvolution.map (f : R →+* S) {x : PolarizedGroupElem n R}
    (hx : IsOddCosetInvolution x) :
    IsOddCosetInvolution (mapRingHom n f x) := by
  refine ⟨hx.1, ?_⟩
  rw [← map_pow, hx.2, map_one]

end Functoriality

section ConcreteProducersAndSharpness

/-- Canonical orthogonal odd-coset involution `orthInvolution n R = ⟨1, 1, 1⟩` ($J = I_n, a = 1$)
with CHT multiplier $\nu = -1$. -/
def orthInvolution (n : ℕ) (R : Type*) [CommRing R] : PolarizedGroupElem n R := jElem n R

/-- `orthInvolution n R` has odd component `1`. -/
@[simp] lemma orthInvolution_comp (n : ℕ) (R : Type*) [CommRing R] :
    (orthInvolution n R).comp = 1 := rfl

/-- `orthInvolution n R` is an involution (`^ 2 = 1`). -/
@[scoped simp] lemma orthInvolution_sq (n : ℕ) (R : Type*) [CommRing R] :
    (orthInvolution n R) ^ 2 = 1 := jElem_sq

/-- `orthInvolution n R` has CHT multiplier `-1`. -/
@[simp] lemma multiplierHom_orthInvolution (n : ℕ) (R : Type*) [CommRing R] :
    multiplierHom n R (orthInvolution n R) = -1 := multiplierHom_jElem

/-- Alternating diagonal sign entries `(-1) ^ (i : ℕ)`. -/
def diagSignEntry {n : ℕ} (R : Type*) [CommRing R] (i : Fin n) : R := (-1 : R) ^ (i : ℕ)

/-- Self-inverse law for the alternating-sign diagonal matrix. -/
lemma diagSignEntry_mul_self {n : ℕ} (R : Type*) [CommRing R] :
    Matrix.diagonal (diagSignEntry (n := n) R) * Matrix.diagonal (diagSignEntry (n := n) R) =
      1 := by
  rw [Matrix.diagonal_mul_diagonal]
  have hdiag : (fun i : Fin n => diagSignEntry R i * diagSignEntry R i) = fun _ => (1 : R) := by
    funext i
    unfold diagSignEntry
    rw [← sq, ← pow_mul, mul_comm (i : ℕ) 2, pow_mul]
    simp
  rw [hdiag, Matrix.diagonal_one]

/-- Diagonal alternating-sign matrix in `GL_n(R)`, self-inverse since `((-1)^i)^2 = 1`. -/
def diagSignGL (n : ℕ) (R : Type*) [CommRing R] :
    Matrix.GeneralLinearGroup (Fin n) R where
  val := Matrix.diagonal (diagSignEntry R)
  inv := Matrix.diagonal (diagSignEntry R)
  val_inv := diagSignEntry_mul_self R
  inv_val := diagSignEntry_mul_self R

/-- Non-scalar symmetric orthogonal involution `⟨diagSignGL n R, 1, 1⟩` with $\nu = -1$. -/
def signedOrthInvolution (n : ℕ) (R : Type*) [CommRing R] : PolarizedGroupElem n R :=
  ⟨diagSignGL n R, 1, 1⟩

/-- `signedOrthInvolution n R` has odd component `1`. -/
@[simp] lemma signedOrthInvolution_comp (n : ℕ) (R : Type*) [CommRing R] :
    (signedOrthInvolution n R).comp = 1 := rfl

/-- `signedOrthInvolution n R` is an involution (`^ 2 = 1`). -/
@[scoped simp] lemma signedOrthInvolution_sq (n : ℕ) (R : Type*) [CommRing R] :
    (signedOrthInvolution n R) ^ 2 = 1 := by
  unfold signedOrthInvolution
  rw [oddCoset_sq_eq_one_iff]
  refine ⟨?_, one_pow 2⟩
  rw [Units.val_one, one_smul]
  exact Matrix.diagonal_transpose (diagSignEntry R)

/-- `signedOrthInvolution n R` has CHT multiplier `-1`. -/
@[simp] lemma multiplierHom_signedOrthInvolution (n : ℕ) (R : Type*) [CommRing R] :
    multiplierHom n R (signedOrthInvolution n R) = -1 := by
  unfold signedOrthInvolution
  rw [multiplierHom_mk_one]

/-- `signedOrthInvolution n R` satisfies `IsOddCosetInvolution`. -/
theorem isOddCosetInvolution_signedOrthInvolution (n : ℕ) (R : Type*) [CommRing R] :
    IsOddCosetInvolution (signedOrthInvolution n R) :=
  ⟨rfl, signedOrthInvolution_sq n R⟩

/-- Standard $2 \times 2$ alternating matrix `[[0, 1], [-1, 0]]`. -/
def sympMat2 (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![0, 1], ![-1, 0]]

/-- Skew-symmetry `(sympMat2 R).transpose = -sympMat2 R`. -/
@[scoped simp] lemma sympMat2_transpose (R : Type*) [CommRing R] :
    (sympMat2 R).transpose = -sympMat2 R := by
  apply matrix_fin2_ext
  · simp [sympMat2]
  · simp [sympMat2]
  · simp [sympMat2]
  · simp [sympMat2]

/-- Right inverse identity `sympMat2 R * (-sympMat2 R) = 1`. -/
lemma sympMat2_mul_neg (R : Type*) [CommRing R] : sympMat2 R * (-sympMat2 R) = 1 := by
  apply matrix_fin2_ext
  · simp [sympMat2, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [sympMat2, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [sympMat2, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [sympMat2, Matrix.mul_apply, Fin.sum_univ_two]

/-- Left inverse identity `(-sympMat2 R) * sympMat2 R = 1`. -/
lemma neg_sympMat2_mul (R : Type*) [CommRing R] : (-sympMat2 R) * sympMat2 R = 1 := by
  rw [neg_mul_comm]
  exact sympMat2_mul_neg R

/-- Standard symplectic matrix $J_2 \in \mathrm{GL}_2(R)$ with explicit inverse $-J_2$. -/
def sympGL2 (R : Type*) [CommRing R] : Matrix.GeneralLinearGroup (Fin 2) R where
  val := sympMat2 R
  inv := -sympMat2 R
  val_inv := sympMat2_mul_neg R
  inv_val := neg_sympMat2_mul R

/-- Underlying matrix of `sympGL2 R` is `sympMat2 R`. -/
@[scoped simp] lemma val_sympGL2 (R : Type*) [CommRing R] :
    (sympGL2 R : Matrix (Fin 2) (Fin 2) R) = sympMat2 R := rfl

/-- **Standard Symplectic Odd-Coset Involution** `sympInvolution2 R = ⟨sympGL2 R, -1, 1⟩` in
`PolarizedGroupElem 2 R`, realizing `multiplierHom = +1`. -/
def sympInvolution2 (R : Type*) [CommRing R] : PolarizedGroupElem 2 R := ⟨sympGL2 R, -1, 1⟩

/-- `sympInvolution2 R` lies in the odd coset (`comp = 1`). -/
@[simp] lemma sympInvolution2_comp (R : Type*) [CommRing R] : (sympInvolution2 R).comp = 1 := rfl

/-- `sympInvolution2 R` is an involution (`^ 2 = 1`) in `PolarizedGroupElem 2 R`. -/
@[scoped simp]
theorem sympInvolution2_sq (R : Type*) [CommRing R] : (sympInvolution2 R) ^ 2 = 1 := by
  unfold sympInvolution2
  rw [oddCoset_sq_eq_one_iff]
  refine ⟨?_, ?_⟩
  · rw [val_sympGL2, sympMat2_transpose, Units.val_neg, Units.val_one, neg_one_smul]
  · rw [neg_sq, one_pow]

/-- `sympInvolution2 R` has CHT multiplier `+1`. -/
@[simp] theorem multiplierHom_sympInvolution2 (R : Type*) [CommRing R] :
    multiplierHom 2 R (sympInvolution2 R) = 1 := by
  unfold sympInvolution2
  rw [multiplierHom_mk_one, neg_neg]

/-- `sympInvolution2 R` satisfies `IsOddCosetInvolution` over every commutative ring `R`. -/
theorem isOddCosetInvolution_sympInvolution2 (R : Type*) [CommRing R] :
    IsOddCosetInvolution (sympInvolution2 R) := ⟨rfl, sympInvolution2_sq R⟩

/-- Concrete `0`-binder rank-$3$ integral orthogonal involution in `PolarizedGroupElem 3 ℤ`. -/
def orthInvolutionThreeInt : PolarizedGroupElem 3 ℤ := orthInvolution 3 ℤ

/-- Concrete `0`-binder rank-$2$ rational symplectic involution in `PolarizedGroupElem 2 ℚ`. -/
def sympInvolutionTwoRat : PolarizedGroupElem 2 ℚ := sympInvolution2 ℚ

/-- Concrete `0`-hypothesis orthogonal producers for `n = 1, 2, 3` over `ℤ`
(with non-scalar $J = \mathrm{diag}(1, -1, 1) \neq I_3$ at $n = 3$). -/
theorem producer_orth_int :
    IsOddCosetInvolution (orthInvolution 1 ℤ) ∧ multiplierHom 1 ℤ (orthInvolution 1 ℤ) = -1 ∧
      IsOddCosetInvolution (orthInvolution 2 ℤ) ∧ multiplierHom 2 ℤ (orthInvolution 2 ℤ) = -1 ∧
      IsOddCosetInvolution (signedOrthInvolution 3 ℤ) ∧
      multiplierHom 3 ℤ (signedOrthInvolution 3 ℤ) = -1 ∧
      signedOrthInvolution 3 ℤ ≠ orthInvolution 3 ℤ := by
  refine ⟨isOddCosetInvolution_jElem 1 ℤ, multiplierHom_orthInvolution 1 ℤ,
    isOddCosetInvolution_jElem 2 ℤ, multiplierHom_orthInvolution 2 ℤ,
    isOddCosetInvolution_signedOrthInvolution 3 ℤ,
    multiplierHom_signedOrthInvolution 3 ℤ, ?_⟩
  intro heq
  have hmat := congrArg (fun x => (x.mat : Matrix (Fin 3) (Fin 3) ℤ) 1 1) heq
  simp [signedOrthInvolution, orthInvolution, jElem, diagSignGL, diagSignEntry] at hmat

/-- Concrete `0`-hypothesis orthogonal producers for `n = 1, 2, 3` over `ℚ` and `ℂ`. -/
theorem producer_orth_rat_complex :
    IsOddCosetInvolution (orthInvolution 1 ℚ) ∧ IsOddCosetInvolution (orthInvolution 2 ℚ) ∧
      IsOddCosetInvolution (signedOrthInvolution 3 ℚ) ∧
      IsOddCosetInvolution (orthInvolution 1 ℂ) ∧ IsOddCosetInvolution (orthInvolution 2 ℂ) ∧
      IsOddCosetInvolution (signedOrthInvolution 3 ℂ) :=
  ⟨isOddCosetInvolution_jElem 1 ℚ, isOddCosetInvolution_jElem 2 ℚ,
    isOddCosetInvolution_signedOrthInvolution 3 ℚ, isOddCosetInvolution_jElem 1 ℂ,
    isOddCosetInvolution_jElem 2 ℂ, isOddCosetInvolution_signedOrthInvolution 3 ℂ⟩

/-- Concrete `0`-hypothesis symplectic producers at `n = 2` over `ℤ`, `ℚ`, and `ℂ`. -/
theorem producer_symp_two_int_rat_complex :
    IsOddCosetInvolution (sympInvolution2 ℤ) ∧ multiplierHom 2 ℤ (sympInvolution2 ℤ) = 1 ∧
      IsOddCosetInvolution (sympInvolution2 ℚ) ∧ multiplierHom 2 ℚ (sympInvolution2 ℚ) = 1 ∧
      IsOddCosetInvolution (sympInvolution2 ℂ) ∧ multiplierHom 2 ℂ (sympInvolution2 ℂ) = 1 :=
  ⟨isOddCosetInvolution_sympInvolution2 ℤ, multiplierHom_sympInvolution2 ℤ,
    isOddCosetInvolution_sympInvolution2 ℚ, multiplierHom_sympInvolution2 ℚ,
    isOddCosetInvolution_sympInvolution2 ℂ, multiplierHom_sympInvolution2 ℂ⟩

/-- Concrete `0`-hypothesis producers for `paritySign`, `jSplitHom`, and `mapRingHom`. -/
theorem producer_structural_maps :
    paritySign ℤ 0 = 1 ∧ paritySign ℤ 1 = -1 ∧
      jSplitHom 1 ℤ (Multiplicative.ofAdd 0) = 1 ∧
      jSplitHom 1 ℤ (Multiplicative.ofAdd 1) = jElem 1 ℤ ∧
      mapRingHom 2 (Int.castRingHom ℚ) (sympInvolution2 ℤ) = sympInvolution2 ℚ ∧
      mapRingHom 3 (Int.castRingHom ℂ) (orthInvolution 3 ℤ) = orthInvolution 3 ℂ := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, mapRingHom_jElem (Int.castRingHom ℂ)⟩
  apply PolarizedGroupElem.ext
  · apply Units.ext
    apply matrix_fin2_ext
    · simp [sympInvolution2, sympGL2, sympMat2]
    · simp [sympInvolution2, sympGL2, sympMat2]
    · simp [sympInvolution2, sympGL2, sympMat2]
    · simp [sympInvolution2, sympGL2, sympMat2]
  · ext
    simp [sympInvolution2]
  · rfl

/-- **Sharpness Counterexample 1 (`Odd n` Cannot Be Dropped)**:
at even dimension `n = 2` (`¬ Odd 2`) over `ℤ` (`IsDomain ℤ` and `(2 : ℤ) ≠ 0`),
`sympInvolution2 ℤ` satisfies `comp = 1` and `^ 2 = 1`, yet has `multiplierHom = 1 ≠ -1`. -/
theorem sharpness_even_dim_has_pos_multiplier_int :
    ¬ Odd 2 ∧ (sympInvolution2 ℤ).comp = 1 ∧ sympInvolution2 ℤ ^ 2 = 1 ∧
      multiplierHom 2 ℤ (sympInvolution2 ℤ) = 1 ∧
      multiplierHom 2 ℤ (sympInvolution2 ℤ) ≠ -1 := by
  refine ⟨by decide, rfl, sympInvolution2_sq ℤ, multiplierHom_sympInvolution2 ℤ, ?_⟩
  rw [multiplierHom_sympInvolution2 ℤ]
  exact units_one_ne_neg_one_of_two_ne_zero (by decide)

/-- The order-4 odd-coset element `⟨1, -1, 1⟩` in `PolarizedGroupElem 1 R` at `n = 1`. -/
def orderFourOddElem1 (R : Type*) [CommRing R] : PolarizedGroupElem 1 R := ⟨1, -1, 1⟩

/-- `orderFourOddElem1 R` lies in the odd coset (`comp = 1`). -/
@[simp] lemma orderFourOddElem1_comp (R : Type*) [CommRing R] :
    (orderFourOddElem1 R).comp = 1 := rfl

/-- `orderFourOddElem1 R` has CHT multiplier `+1` (`-(-1) = 1`). -/
@[simp] lemma multiplierHom_orderFourOddElem1 (R : Type*) [CommRing R] :
    multiplierHom 1 R (orderFourOddElem1 R) = 1 := by
  unfold orderFourOddElem1
  rw [multiplierHom_mk_one, neg_neg]

/-- Explicit square `orderFourOddElem1 R ^ 2 = ⟨scalar (-1), 1, 0⟩`. -/
theorem orderFourOddElem1_sq (R : Type*) [CommRing R] :
    orderFourOddElem1 R ^ 2 =
      ⟨Units.map (Matrix.scalar (Fin 1)).toMonoidHom (-1 : Rˣ), 1, 0⟩ := by
  unfold orderFourOddElem1
  rw [oddCoset_sq_mk, mul_one, glTranspose_one, inv_one, mul_one, neg_sq, one_pow]

/-- Fourth power `orderFourOddElem1 R ^ 4 = 1`. -/
theorem orderFourOddElem1_pow_four (R : Type*) [CommRing R] :
    orderFourOddElem1 R ^ 4 = 1 := by
  have h4 : (4 : ℕ) = 2 * 2 := rfl
  rw [h4, pow_mul, orderFourOddElem1_sq, sq, mk_zero_mul]
  apply PolarizedGroupElem.ext
  · dsimp only
    rw [← map_mul, neg_mul_neg, one_mul, map_one, one_mat]
  · exact mul_one 1
  · rfl

/-- **Sharpness Counterexample 2 (`x ^ 2 = 1` Cannot Be Dropped)**:
at odd dimension `n = 1` over `ℤ`, `orderFourOddElem1 ℤ = ⟨1, -1, 1⟩` has `comp = 1`, `^ 4 = 1`,
and `^ 2 ≠ 1`, achieving `multiplierHom 1 ℤ (orderFourOddElem1 ℤ) = 1 ≠ -1`. -/
theorem sharpness_non_involution_odd_dim_pos_multiplier_int :
    Odd 1 ∧ (orderFourOddElem1 ℤ).comp = 1 ∧ orderFourOddElem1 ℤ ^ 2 ≠ 1 ∧
      orderFourOddElem1 ℤ ^ 4 = 1 ∧ multiplierHom 1 ℤ (orderFourOddElem1 ℤ) = 1 ∧
      multiplierHom 1 ℤ (orderFourOddElem1 ℤ) ≠ -1 := by
  refine ⟨⟨0, rfl⟩, rfl, ?_, orderFourOddElem1_pow_four ℤ,
    multiplierHom_orderFourOddElem1 ℤ, ?_⟩
  · intro hsq
    rw [orderFourOddElem1_sq ℤ] at hsq
    have hentry := congrArg (fun x => (x.mat : Matrix (Fin 1) (Fin 1) ℤ) 0 0) hsq
    simp at hentry
  · rw [multiplierHom_orderFourOddElem1 ℤ]
    exact units_one_ne_neg_one_of_two_ne_zero (by decide)

/-- Proof that `ZMod 2` is an integral domain (without adding any global upstream instance). -/
lemma isDomain_zmod_two : IsDomain (ZMod 2) :=
  @NoZeroDivisors.to_isDomain (ZMod 2) _ ⟨⟨0, 1, by decide⟩⟩ ⟨by decide⟩

/-- **Sharpness Counterexample 3 (`(2 : R) ≠ 0` Is Required to Distinguish `+1` from `-1`)**:
over `ZMod 2` (`IsDomain (ZMod 2)` with `(2 : ZMod 2) = 0`), at odd dimension `n = 1`, the
odd-coset involution `jElem 1 (ZMod 2)` satisfies BOTH `multiplierHom = -1` AND `= 1`. -/
theorem sharpness_char_two_pos_eq_neg_multiplier_zmod2 :
    IsDomain (ZMod 2) ∧ (2 : ZMod 2) = 0 ∧ Odd 1 ∧
      (jElem 1 (ZMod 2)).comp = 1 ∧ jElem 1 (ZMod 2) ^ 2 = 1 ∧
      multiplierHom 1 (ZMod 2) (jElem 1 (ZMod 2)) = -1 ∧
      multiplierHom 1 (ZMod 2) (jElem 1 (ZMod 2)) = 1 := by
  refine ⟨isDomain_zmod_two, rfl, ⟨0, rfl⟩, rfl, jElem_sq, multiplierHom_jElem, ?_⟩
  rw [multiplierHom_jElem]
  decide

end ConcreteProducersAndSharpness

end GaloisRepresentations.DisconnectedPolarizedGroup.SemidirectMultiplier
