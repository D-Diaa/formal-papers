module

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Ring

/-!
# Quadratic Character Induction and the Dihedral–Quaternionic Sign Dichotomy

Explicit two-dimensional monomial induction $\mathrm{Ind}_H^\Delta \psi$ from an index-$2$
subgroup $H = \ker \eta \triangleleft \Delta$, the Schur-irreducibility equivalence, the
Fröhlich–BLGGT–Bellaïche–Chenevier sign $\kappa = \mu(t)^{-1}\psi(t^2) \in \{+1, -1\}$, the
Clozel–Harris–Taylor $\mathcal{G}_2(K)$ complex-conjugation involution and multiplier laws
$\nu(r(c)) = -\kappa$, and $D_8$ vs. $Q_8$ realizations across all four sign regimes.
-/

@[expose] public section

namespace GaloisRepresentations.BellaicheSignDichotomy.DihedralQuaternionSigns

open Matrix

/-! ### Part 1: Elementary $2 \times 2$ matrix and $\mathbb{Z}/2\mathbb{Z}$ helpers -/

section Helpers

private lemma mat2_ext {K : Type*} {A B : Matrix (Fin 2) (Fin 2) K}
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

private lemma mat2_one {K : Type*} [Zero K] [One K] :
    Matrix.of ![![(1 : K), 0], ![0, 1]] = (1 : Matrix (Fin 2) (Fin 2) K) :=
  mat2_ext rfl rfl rfl rfl

private lemma mat2_mul {K : Type*} [Semiring K] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : K) :
    Matrix.of ![![a₁, b₁], ![c₁, d₁]] * Matrix.of ![![a₂, b₂], ![c₂, d₂]] =
      Matrix.of ![![a₁ * a₂ + b₁ * c₂, a₁ * b₂ + b₁ * d₂],
        ![c₁ * a₂ + d₁ * c₂, c₁ * b₂ + d₁ * d₂]] :=
  mat2_ext (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two])
    (by simp [Matrix.mul_apply, Fin.sum_univ_two])

private lemma mat2_transpose {K : Type*} (a b c d : K) :
    (Matrix.of ![![a, b], ![c, d]])ᵀ = Matrix.of ![![a, c], ![b, d]] :=
  mat2_ext rfl rfl rfl rfl

private lemma mat2_smul {K : Type*} [Monoid K] (r a b c d : K) :
    r • Matrix.of ![![a, b], ![c, d]] = Matrix.of ![![r * a, r * b], ![r * c, r * d]] :=
  mat2_ext (by simp [smul_eq_mul]) (by simp [smul_eq_mul])
    (by simp [smul_eq_mul]) (by simp [smul_eq_mul])

private lemma mat2_det {K : Type*} [CommRing K] (a b c d : K) :
    (Matrix.of ![![a, b], ![c, d]]).det = a * d - b * c := by
  rw [Matrix.det_fin_two]
  rfl

private lemma mat2_trace {K : Type*} [AddCommMonoid K] (a b c d : K) :
    (Matrix.of ![![a, b], ![c, d]]).trace = a + d := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]

private lemma mat2_scalar {K : Type*} [CommRing K] (c : K) :
    Matrix.scalar (Fin 2) c = c • (1 : Matrix (Fin 2) (Fin 2) K) :=
  mat2_ext (by simp) (by simp) (by simp) (by simp)

private lemma mult_zmod2_ofAdd_one_ne_one : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide

private lemma mult_zmod2_dichotomy (u : Multiplicative (ZMod 2)) :
    u = 1 ∨ u = Multiplicative.ofAdd 1 := by
  revert u
  decide

private lemma mult_zmod2_mul_eq_one_of_ne_one {u v : Multiplicative (ZMod 2)}
    (hu : u ≠ 1) (hv : v ≠ 1) : u * v = 1 := by
  rw [(mult_zmod2_dichotomy u).resolve_left hu, (mult_zmod2_dichotomy v).resolve_left hv]
  decide

private lemma mult_zmod2_inv_eq_self (u : Multiplicative (ZMod 2)) : u⁻¹ = u := by
  revert u
  decide

end Helpers

/-! ### Part 2: Index-$2$ quadratic character inductions and sign characters -/

section QuadInduction

/-- Parameters for monomial induction $\mathrm{Ind}_H^\Delta \psi$ from an index-$2$ normal subgroup
$H = \ker \eta \triangleleft \Delta$, with coset representative $t \in \Delta \setminus H$
and character $\psi : H \to K^\times$. -/
structure QuadInduction (Δ K : Type*) [Group Δ] [CommRing K] where
  /-- Index-$2$ homomorphism $\eta : \Delta \to \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$. -/
  η : Δ →* Multiplicative (ZMod 2)
  /-- Chosen coset representative $t \in \Delta \setminus \ker \eta$. -/
  t : Δ
  /-- Witness that $t$ maps to the nontrivial element of $\mathbb{Z}/2\mathbb{Z}$. -/
  ht : η t = Multiplicative.ofAdd 1
  /-- Multiplicative character $\psi : \ker \eta \to K^\times$. -/
  ψ : η.ker →* Kˣ

variable {Δ K : Type*} [Group Δ] [CommRing K]

theorem QuadInduction.eta_t_ne_one (B : QuadInduction Δ K) : B.η B.t ≠ 1 := by
  rw [B.ht]
  exact mult_zmod2_ofAdd_one_ne_one

theorem QuadInduction.t_sq_mem_ker (B : QuadInduction Δ K) : B.t ^ 2 ∈ B.η.ker := by
  rw [MonoidHom.mem_ker, sq, map_mul]
  exact mult_zmod2_mul_eq_one_of_ne_one B.eta_t_ne_one B.eta_t_ne_one

/-- The square $t_0 = t^2$ as an element of $H = \ker \eta$. -/
def QuadInduction.tSq (B : QuadInduction Δ K) : B.η.ker := ⟨B.t ^ 2, B.t_sq_mem_ker⟩

theorem QuadInduction.tSq_coe (B : QuadInduction Δ K) : (B.tSq : Δ) = B.t ^ 2 := rfl

theorem QuadInduction.conj_mem_ker (B : QuadInduction Δ K) {δ : Δ} (hδ : δ ∈ B.η.ker) :
    B.t⁻¹ * δ * B.t ∈ B.η.ker := by
  rw [MonoidHom.mem_ker] at hδ ⊢
  rw [map_mul, map_mul, map_inv, hδ, mul_one, inv_mul_cancel]

/-- Conjugation automorphism $h \mapsto t^{-1} h t$ on $H = \ker \eta$. -/
def QuadInduction.tConj (B : QuadInduction Δ K) : B.η.ker →* B.η.ker where
  toFun h := ⟨B.t⁻¹ * (h : Δ) * B.t, B.conj_mem_ker h.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by
    dsimp [Subgroup.coe_mul]
    group)

theorem QuadInduction.tConj_coe (B : QuadInduction Δ K) (h : B.η.ker) :
    ((B.tConj h : B.η.ker) : Δ) = B.t⁻¹ * (h : Δ) * B.t := rfl

theorem QuadInduction.tConj_tSq (B : QuadInduction Δ K) : B.tConj B.tSq = B.tSq :=
  Subtype.ext (by
    simp only [tConj_coe, tSq_coe, sq]
    group)

theorem QuadInduction.mul_t_mem_ker (B : QuadInduction Δ K) {δ : Δ} (hδ : B.η δ ≠ 1) :
    δ * B.t ∈ B.η.ker :=
  MonoidHom.mem_ker.mpr ((map_mul B.η δ B.t).trans
    (mult_zmod2_mul_eq_one_of_ne_one hδ B.eta_t_ne_one))

theorem QuadInduction.inv_t_mul_mem_ker (B : QuadInduction Δ K) {δ : Δ} (hδ : B.η δ ≠ 1) :
    B.t⁻¹ * δ ∈ B.η.ker := by
  rw [MonoidHom.mem_ker, map_mul, map_inv, mult_zmod2_inv_eq_self]
  exact mult_zmod2_mul_eq_one_of_ne_one B.eta_t_ne_one hδ

end QuadInduction

section QuadSignChar

/-- Quadratic sign character $\Delta \to K^\times$ sending $\ker \eta$ to $+1$ and its complement
to $-1$. -/
def quadSignChar {Δ : Type*} (K : Type*) [Group Δ] [CommRing K]
    (η : Δ →* Multiplicative (ZMod 2)) : Δ →* Kˣ where
  toFun δ := if η δ = 1 then 1 else -1
  map_one' := by simp
  map_mul' δ₁ δ₂ := by
    by_cases h₁ : η δ₁ = 1
    · simp [map_mul, h₁]
    · by_cases h₂ : η δ₂ = 1
      · simp [map_mul, h₁, h₂]
      · simp [h₁, h₂, map_mul, mult_zmod2_mul_eq_one_of_ne_one h₁ h₂]

theorem quadSignChar_of_mem_ker {Δ : Type*} (K : Type*) [Group Δ] [CommRing K]
    (η : Δ →* Multiplicative (ZMod 2)) {δ : Δ} (hδ : η δ = 1) :
    quadSignChar K η δ = 1 := by simp [quadSignChar, hδ]

theorem quadSignChar_of_not_mem_ker {Δ : Type*} (K : Type*) [Group Δ] [CommRing K]
    (η : Δ →* Multiplicative (ZMod 2)) {δ : Δ} (hδ : η δ ≠ 1) :
    quadSignChar K η δ = -1 := by simp [quadSignChar, hδ]

theorem quadSignChar_t {Δ K : Type*} [Group Δ] [CommRing K]
    (B : QuadInduction Δ K) : quadSignChar K B.η B.t = -1 :=
  quadSignChar_of_not_mem_ker K B.η B.eta_t_ne_one

end QuadSignChar

/-! ### Part 3: Explicit $2$-dimensional induction $\mathrm{Ind}_H^\Delta \psi$ -/

section QuadInducedRep

variable {Δ K : Type*} [Group Δ] [CommRing K]

/-- Matrix of $\mathrm{Ind}_H^\Delta \psi$ in the coset basis $(1 \otimes 1, t \otimes 1)$. -/
def quadInducedMat (B : QuadInduction Δ K) (δ : Δ) : Matrix (Fin 2) (Fin 2) K :=
  if h : B.η δ = 1 then
    Matrix.of ![![(B.ψ ⟨δ, h⟩ : K), 0], ![0, (B.ψ (B.tConj ⟨δ, h⟩) : K)]]
  else
    Matrix.of ![![0, (B.ψ ⟨δ * B.t, B.mul_t_mem_ker h⟩ : K)],
      ![(B.ψ ⟨B.t⁻¹ * δ, B.inv_t_mul_mem_ker h⟩ : K), 0]]

theorem quadInducedMat_of_mem (B : QuadInduction Δ K) (h : B.η.ker) :
    quadInducedMat B (h : Δ) =
      Matrix.of ![![(B.ψ h : K), 0], ![0, (B.ψ (B.tConj h) : K)]] := by
  have hk : B.η (h : Δ) = 1 := h.2
  simp [quadInducedMat, hk]

theorem quadInducedMat_of_not_mem (B : QuadInduction Δ K) {δ : Δ} (hδ : B.η δ ≠ 1) :
    quadInducedMat B δ =
      Matrix.of ![![0, (B.ψ ⟨δ * B.t, B.mul_t_mem_ker hδ⟩ : K)],
        ![(B.ψ ⟨B.t⁻¹ * δ, B.inv_t_mul_mem_ker hδ⟩ : K), 0]] := by
  simp [quadInducedMat, hδ]

@[simp] theorem quadInducedMat_one (B : QuadInduction Δ K) : quadInducedMat B 1 = 1 := by
  change quadInducedMat B ((1 : B.η.ker) : Δ) = 1
  rw [quadInducedMat_of_mem, B.tConj.map_one, B.ψ.map_one, Units.val_one]
  exact mat2_one

@[simp] theorem quadInducedMat_t (B : QuadInduction Δ K) :
    quadInducedMat B B.t = Matrix.of ![![0, (B.ψ B.tSq : K)], ![1, 0]] := by
  rw [quadInducedMat_of_not_mem B B.eta_t_ne_one,
    show (⟨B.t * B.t, B.mul_t_mem_ker B.eta_t_ne_one⟩ : B.η.ker) = B.tSq from
      Subtype.ext (by simp [QuadInduction.tSq, sq]),
    show (⟨B.t⁻¹ * B.t, B.inv_t_mul_mem_ker B.eta_t_ne_one⟩ : B.η.ker) = 1 from
      Subtype.ext (by simp),
    map_one, Units.val_one]

@[simp] theorem quadInducedMat_t_sq (B : QuadInduction Δ K) :
    quadInducedMat B (B.t ^ 2) =
      Matrix.of ![![(B.ψ B.tSq : K), 0], ![0, (B.ψ B.tSq : K)]] := by
  change quadInducedMat B (B.tSq : Δ) = _
  rw [quadInducedMat_of_mem, B.tConj_tSq]

/-- Multiplicativity of `quadInducedMat` across all four $\mathbb{Z}/2\mathbb{Z}$ coset cases. -/
theorem quadInducedMat_mul (B : QuadInduction Δ K) (δ₁ δ₂ : Δ) :
    quadInducedMat B (δ₁ * δ₂) = quadInducedMat B δ₁ * quadInducedMat B δ₂ := by
  by_cases h₁ : B.η δ₁ = 1
  · by_cases h₂ : B.η δ₂ = 1
    · change quadInducedMat B (((⟨δ₁, h₁⟩ * ⟨δ₂, h₂⟩ : B.η.ker) : Δ)) =
        quadInducedMat B ((⟨δ₁, h₁⟩ : B.η.ker) : Δ) * quadInducedMat B ((⟨δ₂, h₂⟩ : B.η.ker) : Δ)
      rw [quadInducedMat_of_mem, quadInducedMat_of_mem, quadInducedMat_of_mem, mat2_mul,
        map_mul, map_mul, map_mul]
      simp [Units.val_mul]
    · have h₁₂ : B.η (δ₁ * δ₂) ≠ 1 := by rwa [map_mul, h₁, one_mul]
      change quadInducedMat B (δ₁ * δ₂) =
        quadInducedMat B ((⟨δ₁, h₁⟩ : B.η.ker) : Δ) * quadInducedMat B δ₂
      rw [quadInducedMat_of_not_mem B h₁₂, quadInducedMat_of_mem,
        quadInducedMat_of_not_mem B h₂, mat2_mul]
      have e01 : (⟨δ₁ * δ₂ * B.t, B.mul_t_mem_ker h₁₂⟩ : B.η.ker) =
          ⟨δ₁, h₁⟩ * ⟨δ₂ * B.t, B.mul_t_mem_ker h₂⟩ := Subtype.ext (mul_assoc δ₁ δ₂ B.t)
      have e10 : (⟨B.t⁻¹ * (δ₁ * δ₂), B.inv_t_mul_mem_ker h₁₂⟩ : B.η.ker) =
          B.tConj ⟨δ₁, h₁⟩ * ⟨B.t⁻¹ * δ₂, B.inv_t_mul_mem_ker h₂⟩ :=
        Subtype.ext (by
          dsimp [QuadInduction.tConj]
          group)
      rw [e01, e10, map_mul, map_mul]
      simp [Units.val_mul]
  · by_cases h₂ : B.η δ₂ = 1
    · have h₁₂ : B.η (δ₁ * δ₂) ≠ 1 := by rwa [map_mul, h₂, mul_one]
      change quadInducedMat B (δ₁ * δ₂) =
        quadInducedMat B δ₁ * quadInducedMat B ((⟨δ₂, h₂⟩ : B.η.ker) : Δ)
      rw [quadInducedMat_of_not_mem B h₁₂, quadInducedMat_of_not_mem B h₁,
        quadInducedMat_of_mem, mat2_mul]
      have e01 : (⟨δ₁ * δ₂ * B.t, B.mul_t_mem_ker h₁₂⟩ : B.η.ker) =
          ⟨δ₁ * B.t, B.mul_t_mem_ker h₁⟩ * B.tConj ⟨δ₂, h₂⟩ :=
        Subtype.ext (by
          dsimp [QuadInduction.tConj]
          group)
      have e10 : (⟨B.t⁻¹ * (δ₁ * δ₂), B.inv_t_mul_mem_ker h₁₂⟩ : B.η.ker) =
          ⟨B.t⁻¹ * δ₁, B.inv_t_mul_mem_ker h₁⟩ * ⟨δ₂, h₂⟩ :=
        Subtype.ext (mul_assoc B.t⁻¹ δ₁ δ₂).symm
      rw [e01, e10, map_mul, map_mul]
      simp [Units.val_mul]
    · have h₁₂ : B.η (δ₁ * δ₂) = 1 := by
        rw [map_mul]
        exact mult_zmod2_mul_eq_one_of_ne_one h₁ h₂
      change quadInducedMat B ((⟨δ₁ * δ₂, h₁₂⟩ : B.η.ker) : Δ) =
        quadInducedMat B δ₁ * quadInducedMat B δ₂
      rw [quadInducedMat_of_mem, quadInducedMat_of_not_mem B h₁,
        quadInducedMat_of_not_mem B h₂, mat2_mul]
      have e00 : (⟨δ₁ * δ₂, h₁₂⟩ : B.η.ker) =
          ⟨δ₁ * B.t, B.mul_t_mem_ker h₁⟩ * ⟨B.t⁻¹ * δ₂, B.inv_t_mul_mem_ker h₂⟩ :=
        Subtype.ext (by
          dsimp
          group)
      have e11 : B.tConj ⟨δ₁ * δ₂, h₁₂⟩ =
          ⟨B.t⁻¹ * δ₁, B.inv_t_mul_mem_ker h₁⟩ * ⟨δ₂ * B.t, B.mul_t_mem_ker h₂⟩ :=
        Subtype.ext (by
          dsimp [QuadInduction.tConj]
          group)
      rw [e11, e00, map_mul, map_mul]
      simp [Units.val_mul]

/-- Monomial induced representation $\mathrm{Ind}_H^\Delta \psi : \Delta \to \mathrm{GL}_2(K)$. -/
def quadInducedRep (B : QuadInduction Δ K) :
    Δ →* Matrix.GeneralLinearGroup (Fin 2) K where
  toFun δ :=
    { val := quadInducedMat B δ
      inv := quadInducedMat B δ⁻¹
      val_inv := by rw [← quadInducedMat_mul, mul_inv_cancel, quadInducedMat_one]
      inv_val := by rw [← quadInducedMat_mul, inv_mul_cancel, quadInducedMat_one] }
  map_one' := Units.ext (quadInducedMat_one B)
  map_mul' δ₁ δ₂ := Units.ext (quadInducedMat_mul B δ₁ δ₂)

theorem coe_quadInducedRep (B : QuadInduction Δ K) (δ : Δ) :
    (quadInducedRep B δ : Matrix (Fin 2) (Fin 2) K) = quadInducedMat B δ := rfl

theorem trace_quadInducedMat_of_mem (B : QuadInduction Δ K) (h : B.η.ker) :
    (quadInducedMat B (h : Δ)).trace = (B.ψ h : K) + (B.ψ (B.tConj h) : K) := by
  rw [quadInducedMat_of_mem, mat2_trace]

theorem trace_quadInducedMat_of_not_mem (B : QuadInduction Δ K)
    {δ : Δ} (hδ : B.η δ ≠ 1) : (quadInducedMat B δ).trace = 0 := by
  rw [quadInducedMat_of_not_mem B hδ, mat2_trace, add_zero]

/-- Determinant character $\det \circ \mathrm{Ind}_H^\Delta \psi : \Delta \to K^\times$. -/
def quadInducedDet (B : QuadInduction Δ K) : Δ →* Kˣ :=
  Matrix.GeneralLinearGroup.det.comp (quadInducedRep B)

theorem coe_quadInducedDet (B : QuadInduction Δ K) (δ : Δ) :
    (quadInducedDet B δ : K) = (quadInducedMat B δ).det := rfl

theorem quadInducedDet_mem (B : QuadInduction Δ K) (h : B.η.ker) :
    quadInducedDet B (h : Δ) = B.ψ h * B.ψ (B.tConj h) :=
  Units.ext (by
    rw [coe_quadInducedDet, quadInducedMat_of_mem, mat2_det, Units.val_mul]
    ring)

theorem quadInducedDet_t (B : QuadInduction Δ K) :
    quadInducedDet B B.t = -B.ψ B.tSq :=
  Units.ext (by
    rw [coe_quadInducedDet, quadInducedMat_t, mat2_det, Units.val_neg]
    ring)

end QuadInducedRep

/-! ### Part 4: Exact Schur-irreducibility criterion for $\mathrm{Ind}_H^\Delta \psi$ -/

section SchurCommRing

variable {Δ K : Type*} [Group Δ] [CommRing K]

/-- Predicate asserting that a $2 \times 2$ matrix over $K$ is scalar. -/
def IsScalarMat2 (A : Matrix (Fin 2) (Fin 2) K) : Prop := ∃ c : K, A = Matrix.scalar (Fin 2) c

theorem isScalarMat2_scalar (c : K) : IsScalarMat2 (Matrix.scalar (Fin 2) c) := ⟨c, rfl⟩

@[simp] theorem isScalarMat2_one : IsScalarMat2 (1 : Matrix (Fin 2) (Fin 2) K) :=
  ⟨1, (map_one (Matrix.scalar (Fin 2))).symm⟩

@[simp] theorem isScalarMat2_zero : IsScalarMat2 (0 : Matrix (Fin 2) (Fin 2) K) :=
  ⟨0, (map_zero (Matrix.scalar (Fin 2))).symm⟩

theorem isScalarMat2_iff_entries (A : Matrix (Fin 2) (Fin 2) K) :
    IsScalarMat2 A ↔ A 0 1 = 0 ∧ A 1 0 = 0 ∧ A 0 0 = A 1 1 := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨by simp, by simp, by simp⟩
  · rintro ⟨h01, h10, hdiag⟩
    exact ⟨A 0 0, mat2_ext (by simp) (by simpa using h01) (by simpa using h10)
      (by simpa using hdiag.symm)⟩

/-- Schur-commutant irreducibility of $\rho : \Delta \to \mathrm{GL}_2(K)$. -/
def IsSchurIrreducible2 (ρ : Δ →* Matrix.GeneralLinearGroup (Fin 2) K) : Prop :=
  ∀ A : Matrix (Fin 2) (Fin 2) K,
    (∀ δ : Δ, A * (ρ δ : Matrix (Fin 2) (Fin 2) K) =
      (ρ δ : Matrix (Fin 2) (Fin 2) K) * A) → IsScalarMat2 A

theorem quadInducedMat_t_comm_of_forall_tConj_eq (B : QuadInduction Δ K)
    (heq : ∀ h : B.η.ker, B.ψ (B.tConj h) = B.ψ h) (δ : Δ) :
    quadInducedMat B B.t * quadInducedMat B δ = quadInducedMat B δ * quadInducedMat B B.t := by
  have hscal : ∀ h : B.η.ker, quadInducedMat B (h : Δ) = Matrix.scalar (Fin 2) (B.ψ h : K) := by
    intro h
    rw [quadInducedMat_of_mem, heq h, mat2_scalar]
    exact mat2_ext (by simp) (by simp) (by simp) (by simp)
  by_cases hδ : B.η δ = 1
  · rw [show δ = (⟨δ, hδ⟩ : B.η.ker) from rfl, hscal]
    exact (Matrix.scalar_commute (B.ψ ⟨δ, hδ⟩ : K) (mul_comm _) (quadInducedMat B B.t)).symm
  · let h : B.η.ker := ⟨B.t⁻¹ * δ, B.inv_t_mul_mem_ker hδ⟩
    rw [show δ = B.t * (h : Δ) from (mul_inv_cancel_left B.t δ).symm, quadInducedMat_mul, hscal h,
      Matrix.mul_assoc (quadInducedMat B B.t) (Matrix.scalar (Fin 2) (B.ψ h : K)),
      (Matrix.scalar_commute (B.ψ h : K) (mul_comm _) (quadInducedMat B B.t)).eq]

theorem exists_tConj_ne_of_isSchurIrreducible2_quadInducedRep [Nontrivial K]
    (B : QuadInduction Δ K) (hirr : IsSchurIrreducible2 (quadInducedRep B)) :
    ∃ h : B.η.ker, B.ψ (B.tConj h) ≠ B.ψ h := by
  by_contra hnot
  push Not at hnot
  have hscal := hirr (quadInducedMat B B.t) (quadInducedMat_t_comm_of_forall_tConj_eq B hnot)
  rw [isScalarMat2_iff_entries, quadInducedMat_t] at hscal
  exact one_ne_zero hscal.2.1

end SchurCommRing

theorem isScalarMat2_one_rat : IsScalarMat2 (1 : Matrix (Fin 2) (Fin 2) ℚ) := isScalarMat2_one

theorem isScalarMat2_one_complex : IsScalarMat2 (1 : Matrix (Fin 2) (Fin 2) ℂ) := isScalarMat2_one

section SchurField

variable {Δ K : Type*} [Group Δ] [Field K]

private lemma eq_zero_of_comm_ne {a b x : K} (hne : b - a ≠ 0) (h : x * b = a * x) : x = 0 := by
  refine (mul_eq_zero.mp (?_ : (b - a) * x = 0)).resolve_left hne
  calc (b - a) * x = x * b - a * x := by ring
    _ = 0 := sub_eq_zero.mpr h

theorem isSchurIrreducible2_quadInducedRep_of_exists_ne (B : QuadInduction Δ K)
    (hne : ∃ h : B.η.ker, B.ψ (B.tConj h) ≠ B.ψ h) :
    IsSchurIrreducible2 (quadInducedRep B) := by
  rcases hne with ⟨h₀, hh₀⟩
  intro A hcomm
  rw [isScalarMat2_iff_entries]
  have hAh₀ := hcomm (h₀ : Δ)
  rw [coe_quadInducedRep, quadInducedMat_of_mem] at hAh₀
  have h01 : A 0 1 = 0 := eq_zero_of_comm_ne (sub_ne_zero.mpr fun h ↦ hh₀ (Units.ext h))
    (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hAh₀ 0) 1)
  have h10 : A 1 0 = 0 := eq_zero_of_comm_ne (sub_ne_zero.mpr fun h ↦ hh₀ (Units.ext h.symm))
    (by simpa [Matrix.mul_apply, Fin.sum_univ_two] using congr_fun (congr_fun hAh₀ 1) 0)
  have hAt := hcomm B.t
  rw [coe_quadInducedRep, quadInducedMat_t] at hAt
  exact ⟨h01, h10, by simpa [Matrix.mul_apply, Fin.sum_univ_two, h01, h10] using
    (congr_fun (congr_fun hAt 1) 0).symm⟩

/-- **Exact Schur-Irreducibility Equivalence for $\mathrm{Ind}_H^\Delta \psi$**. -/
theorem isSchurIrreducible2_quadInducedRep_iff (B : QuadInduction Δ K) :
    IsSchurIrreducible2 (quadInducedRep B) ↔ ∃ h : B.η.ker, B.ψ (B.tConj h) ≠ B.ψ h :=
  ⟨exists_tConj_ne_of_isSchurIrreducible2_quadInducedRep B,
    isSchurIrreducible2_quadInducedRep_of_exists_ne B⟩

end SchurField

/-! ### Part 5: Induced sign $\kappa = \mu(t)^{-1}\psi(t^2)$ and pairing uniqueness -/

section PolarizedCommRing

variable {Δ K : Type*} [Group Δ] [CommRing K]

/-- Norm compatibility $\psi(h)\psi(t^{-1} h t) = \mu(h)$ on $H = \ker \eta$. -/
def IsNormCompatible (B : QuadInduction Δ K) (μ : Δ →* Kˣ) : Prop :=
  ∀ h : B.η.ker, B.ψ h * B.ψ (B.tConj h) = μ (h : Δ)

theorem isNormCompatible_quadInducedDet (B : QuadInduction Δ K) :
    IsNormCompatible B (quadInducedDet B) := fun h ↦ (quadInducedDet_mem B h).symm

theorem isNormCompatible_quadInducedDet_mul_sign (B : QuadInduction Δ K) :
    IsNormCompatible B (quadInducedDet B * quadSignChar K B.η) := fun h ↦ by
  rw [MonoidHom.mul_apply, quadSignChar_of_mem_ker K B.η h.2, mul_one]
  exact (quadInducedDet_mem B h).symm

theorem mu_t_sq_eq_psi_tSq_sq {B : QuadInduction Δ K} {μ : Δ →* Kˣ}
    (hμ : IsNormCompatible B μ) : (μ B.t) ^ 2 = (B.ψ B.tSq) ^ 2 := by
  calc (μ B.t) ^ 2 = μ (B.tSq : Δ) := (map_pow μ B.t 2).symm
    _ = B.ψ B.tSq * B.ψ (B.tConj B.tSq) := (hμ B.tSq).symm
    _ = (B.ψ B.tSq) ^ 2 := by rw [B.tConj_tSq, sq]

/-- Fröhlich–BLGGT–Bellaïche–Chenevier induced sign $\kappa(B, \mu) = \mu(t)^{-1}\psi(t^2)$. -/
def inducedSign (B : QuadInduction Δ K) (μ : Δ →* Kˣ) : Kˣ := (μ B.t)⁻¹ * B.ψ B.tSq

theorem inducedSign_def (B : QuadInduction Δ K) (μ : Δ →* Kˣ) :
    inducedSign B μ = (μ B.t)⁻¹ * B.ψ B.tSq := rfl

theorem inducedSign_sq_eq_one {B : QuadInduction Δ K} {μ : Δ →* Kˣ}
    (hμ : IsNormCompatible B μ) : (inducedSign B μ) ^ 2 = 1 := by
  rw [inducedSign_def, mul_pow, inv_pow, mu_t_sq_eq_psi_tSq_sq hμ, inv_mul_cancel]

private lemma coe_inducedSign_mul_self {B : QuadInduction Δ K} {μ : Δ →* Kˣ}
    (hμ : IsNormCompatible B μ) : (inducedSign B μ : K) * (inducedSign B μ : K) = 1 := by
  rw [← Units.val_mul, ← sq, inducedSign_sq_eq_one hμ, Units.val_one]

theorem inducedSign_mul_mu_t (B : QuadInduction Δ K) (μ : Δ →* Kˣ) :
    inducedSign B μ * μ B.t = B.ψ B.tSq := by
  rw [inducedSign_def, mul_comm (μ B.t)⁻¹ (B.ψ B.tSq), mul_assoc, inv_mul_cancel, mul_one]

theorem inducedSign_mul_psi_tSq {B : QuadInduction Δ K} {μ : Δ →* Kˣ}
    (hμ : IsNormCompatible B μ) : inducedSign B μ * B.ψ B.tSq = μ B.t := by
  rw [← inducedSign_mul_mu_t B μ, ← mul_assoc, ← sq, inducedSign_sq_eq_one hμ, one_mul]

theorem inducedSign_eq_one_iff (B : QuadInduction Δ K) (μ : Δ →* Kˣ) :
    inducedSign B μ = 1 ↔ μ B.t = B.ψ B.tSq := by rw [inducedSign_def, inv_mul_eq_one]

theorem inducedSign_eq_neg_one_iff (B : QuadInduction Δ K) (μ : Δ →* Kˣ) :
    inducedSign B μ = -1 ↔ μ B.t = -B.ψ B.tSq :=
  ⟨fun hκ ↦ by
      calc μ B.t = -((-1 : Kˣ) * μ B.t) := by simp
        _ = -B.ψ B.tSq := by rw [← hκ, inducedSign_mul_mu_t],
    fun hμt ↦ by
      rw [inducedSign_def, hμt]
      exact Units.ext (by simp)⟩

@[simp] theorem inducedSign_quadInducedDet (B : QuadInduction Δ K) :
    inducedSign B (quadInducedDet B) = -1 :=
  (inducedSign_eq_neg_one_iff B _).mpr (quadInducedDet_t B)

@[simp] theorem inducedSign_quadInducedDet_mul_sign (B : QuadInduction Δ K) :
    inducedSign B (quadInducedDet B * quadSignChar K B.η) = 1 := by
  rw [inducedSign_eq_one_iff, MonoidHom.mul_apply, quadInducedDet_t, quadSignChar_t]
  simp

/-- Antidiagonal Gram matrix $J_{B,\mu} = \begin{pmatrix} 0 & 1 \\ \kappa & 0 \end{pmatrix}$. -/
def inducedPairingMat (B : QuadInduction Δ K) (μ : Δ →* Kˣ) : Matrix (Fin 2) (Fin 2) K :=
  Matrix.of ![![0, 1], ![(inducedSign B μ : K), 0]]

theorem det_inducedPairingMat (B : QuadInduction Δ K) (μ : Δ →* Kˣ) :
    (inducedPairingMat B μ).det = -(inducedSign B μ : K) := by
  rw [inducedPairingMat, mat2_det]
  ring

theorem isUnit_det_inducedPairingMat (B : QuadInduction Δ K) (μ : Δ →* Kˣ) :
    IsUnit (inducedPairingMat B μ).det := by
  rw [det_inducedPairingMat]
  exact (-inducedSign B μ).isUnit

theorem transpose_inducedPairingMat {B : QuadInduction Δ K} {μ : Δ →* Kˣ}
    (hμ : IsNormCompatible B μ) :
    (inducedPairingMat B μ)ᵀ = (inducedSign B μ : K) • inducedPairingMat B μ := by
  rw [inducedPairingMat, mat2_transpose, mat2_smul]
  exact mat2_ext (by simp) (by simp) (by simpa using (coe_inducedSign_mul_self hμ).symm) (by simp)

theorem inducedPairingMat_mul_transpose {B : QuadInduction Δ K} {μ : Δ →* Kˣ}
    (hμ : IsNormCompatible B μ) : inducedPairingMat B μ * (inducedPairingMat B μ)ᵀ = 1 := by
  rw [inducedPairingMat, mat2_transpose, mat2_mul, ← mat2_one]
  exact mat2_ext (by simp) (by simp) (by simp) (by simpa using coe_inducedSign_mul_self hμ)

theorem transpose_mul_inducedPairingMat {B : QuadInduction Δ K} {μ : Δ →* Kˣ}
    (hμ : IsNormCompatible B μ) : (inducedPairingMat B μ)ᵀ * inducedPairingMat B μ = 1 := by
  rw [inducedPairingMat, mat2_transpose, mat2_mul, ← mat2_one]
  exact mat2_ext (by simpa using coe_inducedSign_mul_self hμ) (by simp) (by simp) (by simp)

/-- Predicate for a $\mu$-multiplier-invariant bilinear form
$\rho(\delta)^T M \rho(\delta) = \mu(\delta) M$. -/
def IsMultiplierInvariantForm (ρ : Δ →* Matrix.GeneralLinearGroup (Fin 2) K) (μ : Δ →* Kˣ)
    (M : Matrix (Fin 2) (Fin 2) K) : Prop :=
  ∀ δ : Δ,
    (ρ δ : Matrix (Fin 2) (Fin 2) K)ᵀ * M * (ρ δ : Matrix (Fin 2) (Fin 2) K) = (μ δ : K) • M

/-- Nondegenerate symmetric ($\kappa = +1$, orthogonal) $\mu$-invariant bilinear pairing. -/
def IsOrthogonalPairing (ρ : Δ →* Matrix.GeneralLinearGroup (Fin 2) K) (μ : Δ →* Kˣ)
    (M : Matrix (Fin 2) (Fin 2) K) : Prop :=
  IsUnit M.det ∧ Mᵀ = M ∧ IsMultiplierInvariantForm ρ μ M

/-- Nondegenerate skew-symmetric ($\kappa = -1$, symplectic) $\mu$-invariant bilinear pairing. -/
def IsSymplecticPairing (ρ : Δ →* Matrix.GeneralLinearGroup (Fin 2) K) (μ : Δ →* Kˣ)
    (M : Matrix (Fin 2) (Fin 2) K) : Prop :=
  IsUnit M.det ∧ Mᵀ = -M ∧ IsMultiplierInvariantForm ρ μ M

private lemma invariant_at_mul {ρ : Δ →* Matrix.GeneralLinearGroup (Fin 2) K} {μ : Δ →* Kˣ}
    {M : Matrix (Fin 2) (Fin 2) K} {g₁ g₂ : Δ}
    (h₁ : (ρ g₁ : Matrix (Fin 2) (Fin 2) K)ᵀ * M * (ρ g₁ : Matrix (Fin 2) (Fin 2) K) =
      (μ g₁ : K) • M)
    (h₂ : (ρ g₂ : Matrix (Fin 2) (Fin 2) K)ᵀ * M * (ρ g₂ : Matrix (Fin 2) (Fin 2) K) =
      (μ g₂ : K) • M) :
    (ρ (g₁ * g₂) : Matrix (Fin 2) (Fin 2) K)ᵀ * M *
      (ρ (g₁ * g₂) : Matrix (Fin 2) (Fin 2) K) = (μ (g₁ * g₂) : K) • M := by
  rw [map_mul ρ, map_mul μ, Units.val_mul, Units.val_mul, Matrix.transpose_mul]
  calc ((ρ g₂ : Matrix (Fin 2) (Fin 2) K)ᵀ * (ρ g₁ : Matrix (Fin 2) (Fin 2) K)ᵀ) * M *
          ((ρ g₁ : Matrix (Fin 2) (Fin 2) K) * (ρ g₂ : Matrix (Fin 2) (Fin 2) K))
      = (ρ g₂ : Matrix (Fin 2) (Fin 2) K)ᵀ *
          ((ρ g₁ : Matrix (Fin 2) (Fin 2) K)ᵀ * M * (ρ g₁ : Matrix (Fin 2) (Fin 2) K)) *
          (ρ g₂ : Matrix (Fin 2) (Fin 2) K) := by simp [Matrix.mul_assoc]
    _ = ((μ g₁ : K) * (μ g₂ : K)) • M := by
        rw [h₁, Matrix.mul_smul, Matrix.smul_mul, h₂, smul_smul]

/-- **Exact Polarized Pairing Theorem for $\mathrm{Ind}_H^\Delta \psi$**. -/
theorem isMultiplierInvariantForm_inducedPairingMat {B : QuadInduction Δ K} {μ : Δ →* Kˣ}
    (hμ : IsNormCompatible B μ) :
    IsMultiplierInvariantForm (quadInducedRep B) μ (inducedPairingMat B μ) := by
  have hmem : ∀ h : B.η.ker,
      (quadInducedRep B (h : Δ) : Matrix (Fin 2) (Fin 2) K)ᵀ * inducedPairingMat B μ *
        (quadInducedRep B (h : Δ) : Matrix (Fin 2) (Fin 2) K) =
        (μ (h : Δ) : K) • inducedPairingMat B μ := by
    intro h
    have hnorm : (B.ψ h : K) * (B.ψ (B.tConj h) : K) = (μ (h : Δ) : K) := by
      rw [← Units.val_mul, hμ h]
    have he10 : (B.ψ (B.tConj h) : K) * (inducedSign B μ : K) * (B.ψ h : K) =
        (μ (h : Δ) : K) * (inducedSign B μ : K) := by
      calc (B.ψ (B.tConj h) : K) * (inducedSign B μ : K) * (B.ψ h : K)
          = ((B.ψ h : K) * (B.ψ (B.tConj h) : K)) * (inducedSign B μ : K) := by ring
        _ = (μ (h : Δ) : K) * (inducedSign B μ : K) := by rw [hnorm]
    rw [coe_quadInducedRep, quadInducedMat_of_mem, inducedPairingMat, mat2_transpose, mat2_mul,
      mat2_mul, mat2_smul]
    exact mat2_ext (by simp) (by simpa [mul_assoc] using hnorm) (by simpa using he10) (by simp)
  have ht : (quadInducedRep B B.t : Matrix (Fin 2) (Fin 2) K)ᵀ * inducedPairingMat B μ *
      (quadInducedRep B B.t : Matrix (Fin 2) (Fin 2) K) = (μ B.t : K) • inducedPairingMat B μ := by
    have h01 : (inducedSign B μ : K) * (B.ψ B.tSq : K) = (μ B.t : K) := by
      rw [← Units.val_mul, inducedSign_mul_psi_tSq hμ]
    have h10 : (B.ψ B.tSq : K) = (μ B.t : K) * (inducedSign B μ : K) := by
      rw [mul_comm, ← Units.val_mul, inducedSign_mul_mu_t B μ]
    rw [coe_quadInducedRep, quadInducedMat_t, inducedPairingMat, mat2_transpose, mat2_mul,
      mat2_mul, mat2_smul]
    exact mat2_ext (by simp) (by simpa using h01) (by simpa using h10) (by simp)
  intro δ
  by_cases hδ : B.η δ = 1
  · exact hmem ⟨δ, hδ⟩
  · rw [show δ = B.t * (⟨B.t⁻¹ * δ, B.inv_t_mul_mem_ker hδ⟩ : B.η.ker) from
      (mul_inv_cancel_left B.t δ).symm]
    exact invariant_at_mul ht (hmem _)

theorem isOrthogonalPairing_inducedPairingMat {B : QuadInduction Δ K} {μ : Δ →* Kˣ}
    (hμ : IsNormCompatible B μ) (hpos : μ B.t = B.ψ B.tSq) :
    IsOrthogonalPairing (quadInducedRep B) μ (inducedPairingMat B μ) := by
  refine ⟨isUnit_det_inducedPairingMat B μ, ?_, isMultiplierInvariantForm_inducedPairingMat hμ⟩
  rw [transpose_inducedPairingMat hμ, (inducedSign_eq_one_iff B μ).mpr hpos, Units.val_one,
    one_smul]

theorem isSymplecticPairing_inducedPairingMat {B : QuadInduction Δ K} {μ : Δ →* Kˣ}
    (hμ : IsNormCompatible B μ) (hneg : μ B.t = -B.ψ B.tSq) :
    IsSymplecticPairing (quadInducedRep B) μ (inducedPairingMat B μ) := by
  refine ⟨isUnit_det_inducedPairingMat B μ, ?_, isMultiplierInvariantForm_inducedPairingMat hμ⟩
  rw [transpose_inducedPairingMat hμ, (inducedSign_eq_neg_one_iff B μ).mpr hneg, Units.val_neg,
    Units.val_one, neg_one_smul]

theorem isSymplecticPairing_quadInducedDet (B : QuadInduction Δ K) :
    IsSymplecticPairing (quadInducedRep B) (quadInducedDet B)
      (inducedPairingMat B (quadInducedDet B)) :=
  isSymplecticPairing_inducedPairingMat (isNormCompatible_quadInducedDet B) (quadInducedDet_t B)

theorem isOrthogonalPairing_quadInducedDet_mul_sign (B : QuadInduction Δ K) :
    IsOrthogonalPairing (quadInducedRep B) (quadInducedDet B * quadSignChar K B.η)
      (inducedPairingMat B (quadInducedDet B * quadSignChar K B.η)) := by
  refine isOrthogonalPairing_inducedPairingMat (isNormCompatible_quadInducedDet_mul_sign B) ?_
  rw [MonoidHom.mul_apply, quadInducedDet_t, quadSignChar_t]
  simp

/-- **Scalar Uniqueness of the Invariant Bilinear Form** under Schur irreducibility. -/
theorem eq_smul_inducedPairingMat_of_invariant {B : QuadInduction Δ K} {μ : Δ →* Kˣ}
    (hirr : IsSchurIrreducible2 (quadInducedRep B))
    (hμ : IsNormCompatible B μ) {M : Matrix (Fin 2) (Fin 2) K}
    (hM : IsMultiplierInvariantForm (quadInducedRep B) μ M) :
    ∃ c : K, M = c • inducedPairingMat B μ := by
  let J := inducedPairingMat B μ
  let A : Matrix (Fin 2) (Fin 2) K := Jᵀ * M
  have hJA : J * A = M := by
    rw [← Matrix.mul_assoc J Jᵀ M, inducedPairingMat_mul_transpose hμ, Matrix.one_mul]
  have hcomm : ∀ δ : Δ,
      A * (quadInducedRep B δ : Matrix (Fin 2) (Fin 2) K) =
        (quadInducedRep B δ : Matrix (Fin 2) (Fin 2) K) * A := by
    intro δ
    let R := quadInducedMat B δ
    let U : Matrix (Fin 2) (Fin 2) K := Rᵀ * J
    let Uinv : Matrix (Fin 2) (Fin 2) K := Jᵀ * (quadInducedMat B δ⁻¹)ᵀ
    have hUinvU : Uinv * U = 1 := by
      have hRRinv : (quadInducedMat B δ⁻¹)ᵀ * Rᵀ = 1 := by
        rw [← Matrix.transpose_mul, ← quadInducedMat_mul, mul_inv_cancel, quadInducedMat_one,
          Matrix.transpose_one]
      calc Uinv * U = Jᵀ * ((quadInducedMat B δ⁻¹)ᵀ * Rᵀ) * J := by simp [Uinv, U, Matrix.mul_assoc]
        _ = 1 := by rw [hRRinv, Matrix.mul_one, transpose_mul_inducedPairingMat hμ]
    have hJR : Rᵀ * J * R = (μ δ : K) • J := isMultiplierInvariantForm_inducedPairingMat hμ δ
    have hMR : Rᵀ * M * R = (μ δ : K) • M := hM δ
    have hUeq : U * (A * R) = U * (R * A) := by
      calc U * (A * R) = Rᵀ * (J * A) * R := by simp [U, Matrix.mul_assoc]
        _ = ((μ δ : K) • J) * A := by rw [hJA, hMR, ← hJA, Matrix.smul_mul]
        _ = U * (R * A) := by
            rw [← hJR]
            simp [U, Matrix.mul_assoc]
    change A * R = R * A
    calc A * R = Uinv * (U * (A * R)) := by rw [← Matrix.mul_assoc, hUinvU, Matrix.one_mul]
      _ = R * A := by rw [hUeq, ← Matrix.mul_assoc, hUinvU, Matrix.one_mul]
  rcases hirr A hcomm with ⟨c, hc⟩
  exact ⟨c, by rw [← hJA, hc, mat2_scalar, Matrix.mul_smul, Matrix.mul_one]⟩

end PolarizedCommRing

section PolarizedField

variable {Δ K : Type*} [Group Δ] [Field K]

private lemma eq_zero_of_eq_neg (hchar : (2 : K) ≠ 0) {c : K} (hc : c = -c) : c = 0 := by
  refine (mul_eq_zero.mp (?_ : (2 : K) * c = 0)).resolve_left hchar
  calc (2 : K) * c = c + c := two_mul c
    _ = -c + c := by nth_rw 1 [hc]
    _ = 0 := neg_add_cancel c

theorem mu_t_eq_or_eq_neg_psi_tSq {B : QuadInduction Δ K} {μ : Δ →* Kˣ}
    (hμ : IsNormCompatible B μ) : μ B.t = B.ψ B.tSq ∨ μ B.t = -B.ψ B.tSq := by
  have hsq : ((μ B.t : K)) ^ 2 = ((B.ψ B.tSq : K)) ^ 2 := by
    exact_mod_cast congr_arg Units.val (mu_t_sq_eq_psi_tSq_sq hμ)
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).imp Units.ext Units.ext

theorem inducedSign_eq_one_or_neg_one {B : QuadInduction Δ K} {μ : Δ →* Kˣ}
    (hμ : IsNormCompatible B μ) : inducedSign B μ = 1 ∨ inducedSign B μ = -1 :=
  (mu_t_eq_or_eq_neg_psi_tSq hμ).imp (inducedSign_eq_one_iff B μ).mpr
    (inducedSign_eq_neg_one_iff B μ).mpr

theorem eq_zero_of_skewSymmetric_invariant_of_mu_t_eq {B : QuadInduction Δ K} {μ : Δ →* Kˣ}
    (hchar : (2 : K) ≠ 0) (hirr : IsSchurIrreducible2 (quadInducedRep B))
    (hμ : IsNormCompatible B μ) (hpos : μ B.t = B.ψ B.tSq)
    {M : Matrix (Fin 2) (Fin 2) K} (hskew : Mᵀ = -M)
    (hM : IsMultiplierInvariantForm (quadInducedRep B) μ M) : M = 0 := by
  rcases eq_smul_inducedPairingMat_of_invariant hirr hμ hM with ⟨c, rfl⟩
  have hsym : c • inducedPairingMat B μ = -(c • inducedPairingMat B μ) := by
    rw [← hskew, Matrix.transpose_smul, transpose_inducedPairingMat hμ,
      (inducedSign_eq_one_iff B μ).mpr hpos, Units.val_one, one_smul]
  have hc : c = -c := by simpa [inducedPairingMat] using congr_fun (congr_fun hsym 0) 1
  rw [eq_zero_of_eq_neg hchar hc, zero_smul]

theorem eq_zero_of_symmetric_invariant_of_mu_t_eq_neg {B : QuadInduction Δ K} {μ : Δ →* Kˣ}
    (hchar : (2 : K) ≠ 0) (hirr : IsSchurIrreducible2 (quadInducedRep B))
    (hμ : IsNormCompatible B μ) (hneg : μ B.t = -B.ψ B.tSq)
    {M : Matrix (Fin 2) (Fin 2) K} (hsym : Mᵀ = M)
    (hM : IsMultiplierInvariantForm (quadInducedRep B) μ M) : M = 0 := by
  rcases eq_smul_inducedPairingMat_of_invariant hirr hμ hM with ⟨c, rfl⟩
  have hskew : -(c • inducedPairingMat B μ) = c • inducedPairingMat B μ := by
    rw [← smul_neg, ← neg_one_smul K (inducedPairingMat B μ), ← Units.val_one, ← Units.val_neg,
      ← (inducedSign_eq_neg_one_iff B μ).mpr hneg, ← transpose_inducedPairingMat hμ,
      ← Matrix.transpose_smul, hsym]
  have hc : c = -c := by simpa [inducedPairingMat] using (congr_fun (congr_fun hskew 0) 1).symm
  rw [eq_zero_of_eq_neg hchar hc, zero_smul]

/-- **Exact Orthogonal Sign Criterion**: when $\mathrm{char}(K) \neq 2$ and
$\mathrm{Ind}_H^\Delta \psi$ is Schur-irreducible, an orthogonal $\mu$-pairing exists iff
$\mu(t) = \psi(t^2)$. -/
theorem orthogonal_pairing_iff_mu_t_eq {B : QuadInduction Δ K} {μ : Δ →* Kˣ}
    (hchar : (2 : K) ≠ 0) (hirr : IsSchurIrreducible2 (quadInducedRep B))
    (hμ : IsNormCompatible B μ) :
    (∃ M : Matrix (Fin 2) (Fin 2) K, IsOrthogonalPairing (quadInducedRep B) μ M) ↔
      μ B.t = B.ψ B.tSq :=
  ⟨fun ⟨M, hdet, hsym, hinv⟩ ↦ (mu_t_eq_or_eq_neg_psi_tSq hμ).resolve_right fun hneg ↦
      not_isUnit_zero (by
        rwa [eq_zero_of_symmetric_invariant_of_mu_t_eq_neg hchar hirr hμ hneg hsym hinv,
          Matrix.det_zero] at hdet),
    fun hpos ↦ ⟨inducedPairingMat B μ, isOrthogonalPairing_inducedPairingMat hμ hpos⟩⟩

/-- **Exact Symplectic Sign Criterion**: when $\mathrm{char}(K) \neq 2$ and
$\mathrm{Ind}_H^\Delta \psi$ is Schur-irreducible, a symplectic $\mu$-pairing exists iff
$\mu(t) = -\psi(t^2)$. -/
theorem symplectic_pairing_iff_mu_t_eq_neg {B : QuadInduction Δ K} {μ : Δ →* Kˣ}
    (hchar : (2 : K) ≠ 0) (hirr : IsSchurIrreducible2 (quadInducedRep B))
    (hμ : IsNormCompatible B μ) :
    (∃ M : Matrix (Fin 2) (Fin 2) K, IsSymplecticPairing (quadInducedRep B) μ M) ↔
      μ B.t = -B.ψ B.tSq :=
  ⟨fun ⟨M, hdet, hskew, hinv⟩ ↦ (mu_t_eq_or_eq_neg_psi_tSq hμ).resolve_left fun hpos ↦
      not_isUnit_zero (by
        rwa [eq_zero_of_skewSymmetric_invariant_of_mu_t_eq hchar hirr hμ hpos hskew hinv,
          Matrix.det_zero] at hdet),
    fun hneg ↦ ⟨inducedPairingMat B μ, isSymplecticPairing_inducedPairingMat hμ hneg⟩⟩

end PolarizedField

/-! ### Part 6: Clozel–Harris–Taylor $\mathcal{G}_2(K)$ complex-conjugation sign laws -/

section CHTBridge

variable {Δ K : Type*} [Group Δ] [CommRing K]

/-- Clozel–Harris–Taylor multiplier $\nu(r(c)) = -\kappa(B, \mu) \in K^\times$ of the odd lift
$r(c) = (J_{B,\mu}^{-1}, \nu_c)\mathfrak{j} \in \mathcal{G}_2(K)$ under
$\mathfrak{j}^2 = (-I_2, 1)$. -/
def chtConjMultiplier (B : QuadInduction Δ K) (μ : Δ →* Kˣ) : Kˣ := -inducedSign B μ

theorem chtConjMultiplier_def (B : QuadInduction Δ K) (μ : Δ →* Kˣ) :
    chtConjMultiplier B μ = -inducedSign B μ := rfl

theorem chtConjMultiplier_eq_neg_one_iff (B : QuadInduction Δ K) (μ : Δ →* Kˣ) :
    chtConjMultiplier B μ = -1 ↔ μ B.t = B.ψ B.tSq := by
  rw [chtConjMultiplier_def, neg_inj, inducedSign_eq_one_iff]

theorem chtConjMultiplier_eq_one_iff (B : QuadInduction Δ K) (μ : Δ →* Kˣ) :
    chtConjMultiplier B μ = 1 ↔ μ B.t = -B.ψ B.tSq := by
  rw [chtConjMultiplier_def, neg_eq_iff_eq_neg, inducedSign_eq_neg_one_iff]

@[simp] theorem chtConjMultiplier_quadInducedDet (B : QuadInduction Δ K) :
    chtConjMultiplier B (quadInducedDet B) = 1 := by
  rw [chtConjMultiplier_def, inducedSign_quadInducedDet, neg_neg]

@[simp] theorem chtConjMultiplier_quadInducedDet_mul_sign (B : QuadInduction Δ K) :
    chtConjMultiplier B (quadInducedDet B * quadSignChar K B.η) = -1 := by
  rw [chtConjMultiplier_def, inducedSign_quadInducedDet_mul_sign]

/-- **CHT $\mathcal{G}_2(K)$ Odd-Involution and Outer-Equivariance Theorem**: the odd element
$r(c) = (J_{B,\mu}^T, -\kappa)\mathfrak{j}$ satisfies the $\mathcal{G}_2(K)$ involution law
$J_{B,\mu}^T \cdot (-\kappa J_{B,\mu}^T) \cdot (-I_2) = I_2$ under $\mathfrak{j}^2 = (-I_2, 1)$
and conjugates $(\mathrm{Ind}(\delta), \mu(\delta))$ to itself via
$J_{B,\mu}^T (\mu(\delta) (\mathrm{Ind}(\delta)^{-1})^T) = \mathrm{Ind}(\delta) J_{B,\mu}^T$. -/
theorem cht_odd_involution_and_equivariance {B : QuadInduction Δ K} {μ : Δ →* Kˣ}
    (hμ : IsNormCompatible B μ) :
    (inducedPairingMat B μ)ᵀ * ((chtConjMultiplier B μ : K) • (inducedPairingMat B μ)ᵀ) *
        (-(1 : Matrix (Fin 2) (Fin 2) K)) = 1 ∧
      ∀ δ : Δ, (inducedPairingMat B μ)ᵀ * ((μ δ : K) • (quadInducedMat B δ⁻¹)ᵀ) =
        quadInducedMat B δ * (inducedPairingMat B μ)ᵀ := by
  constructor
  · have hJtJt : (inducedPairingMat B μ)ᵀ * (inducedPairingMat B μ)ᵀ =
        (inducedSign B μ : K) • (1 : Matrix (Fin 2) (Fin 2) K) := by
      rw [inducedPairingMat, mat2_transpose, mat2_mul]
      exact mat2_ext (by simp) (by simp) (by simp) (by simp)
    rw [Matrix.mul_smul, hJtJt, smul_smul, Matrix.mul_neg, Matrix.mul_one, ← neg_smul,
      chtConjMultiplier_def, Units.val_neg, neg_mul, neg_neg, coe_inducedSign_mul_self hμ,
      one_smul]
  · intro δ
    let R := quadInducedMat B δ
    let Rinv := quadInducedMat B δ⁻¹
    let J := inducedPairingMat B μ
    have hRRinv : Rinvᵀ * Rᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← quadInducedMat_mul, mul_inv_cancel, quadInducedMat_one,
        Matrix.transpose_one]
    have hJR : Rᵀ * J * R = (μ δ : K) • J := isMultiplierInvariantForm_inducedPairingMat hμ δ
    have hJR2 : J * R = (μ δ : K) • (Rinvᵀ * J) := by
      calc J * R = (Rinvᵀ * Rᵀ) * (J * R) := by rw [hRRinv, Matrix.one_mul]
        _ = Rinvᵀ * (Rᵀ * J * R) := by simp [Matrix.mul_assoc]
        _ = (μ δ : K) • (Rinvᵀ * J) := by rw [hJR, Matrix.mul_smul]
    calc Jᵀ * ((μ δ : K) • Rinvᵀ)
        = Jᵀ * ((μ δ : K) • ((Rinvᵀ * J) * Jᵀ)) := by
            rw [Matrix.mul_assoc Rinvᵀ J Jᵀ, inducedPairingMat_mul_transpose hμ, Matrix.mul_one]
      _ = R * Jᵀ := by
            rw [← Matrix.smul_mul, ← hJR2, ← Matrix.mul_assoc Jᵀ (J * R) Jᵀ,
              ← Matrix.mul_assoc Jᵀ J R, transpose_mul_inducedPairingMat hμ, Matrix.one_mul]

end CHTBridge

/-! ### Part 7: Dihedral $D_8$ rational realizations, sharpness, and complex regimes 1 & 2 -/

section DihedralEight

private lemma units_one_ne_neg_one : (1 : ℂˣ) ≠ -1 := fun h ↦ by
  have hval : (1 : ℂ) = -1 := congr_arg Units.val h
  norm_num at hval

/-- Index-$2$ homomorphism $\eta_{D_8} : D_8 \to \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$
with cyclic-$C_4$ kernel $\{r_i\}$. -/
def dihedralEta : DihedralGroup 4 →* Multiplicative (ZMod 2) where
  toFun
    | DihedralGroup.r _ => 1
    | DihedralGroup.sr _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' x y := by
    revert x y
    decide

/-- Underlying $\mathbb{Z}/4\mathbb{Z}$ index of an element of $D_8$. -/
def dihedralRotIdx : DihedralGroup 4 → ZMod 4
  | DihedralGroup.r i => i
  | DihedralGroup.sr i => i

private lemma dihedral_eq_r_of_mem_ker (h : dihedralEta.ker) :
    (h : DihedralGroup 4) = DihedralGroup.r (dihedralRotIdx (h : DihedralGroup 4)) := by
  rcases h with ⟨i | i, hi⟩
  · rfl
  · exact False.elim (mult_zmod2_ofAdd_one_ne_one hi)

/-- Reducible rational induction triple $\mathrm{Ind}_{C_4}^{D_8} 1$ over $\mathbb{Q}$. -/
def dihedralTrivialInd : QuadInduction (DihedralGroup 4) ℚ where
  η := dihedralEta
  t := DihedralGroup.sr 0
  ht := rfl
  ψ := 1

private lemma quadInducedMat_dihedralTrivial_r (i : ZMod 4) :
    quadInducedMat dihedralTrivialInd (DihedralGroup.r i) = 1 := by
  let h : dihedralTrivialInd.η.ker := ⟨DihedralGroup.r i, rfl⟩
  change quadInducedMat dihedralTrivialInd (h : DihedralGroup 4) = 1
  rw [quadInducedMat_of_mem]
  exact mat2_one

private lemma quadInducedMat_dihedralTrivial_sr (i : ZMod 4) :
    quadInducedMat dihedralTrivialInd (DihedralGroup.sr i) =
      Matrix.of ![![(0 : ℚ), 1], ![1, 0]] :=
  quadInducedMat_of_not_mem dihedralTrivialInd mult_zmod2_ofAdd_one_ne_one

/-- **Sharpness of Irreducibility**: $\mathrm{Ind}_{C_4}^{D_8} 1$ is reducible over $\mathbb{Q}$. -/
theorem not_isSchurIrreducible2_dihedralTrivial :
    ¬ IsSchurIrreducible2 (quadInducedRep dihedralTrivialInd) := by
  rw [isSchurIrreducible2_quadInducedRep_iff]
  exact fun ⟨_, hh⟩ ↦ hh rfl

/-- Explicit rational splitting $\mathrm{Ind}_{C_4}^{D_8} 1 \cong 1 \oplus \eta_{D_8}$. -/
theorem dihedralTrivial_splits_one_add_sign (g : DihedralGroup 4) :
    quadInducedMat dihedralTrivialInd g * Matrix.of ![![(1 : ℚ), 1], ![1, -1]] =
      Matrix.of ![![(1 : ℚ), 1], ![1, -1]] *
        Matrix.of ![![1, 0], ![0, (quadSignChar ℚ dihedralEta g : ℚ)]] := by
  cases g with
  | r i =>
    rw [quadInducedMat_dihedralTrivial_r, Matrix.one_mul, quadSignChar_of_mem_ker ℚ dihedralEta rfl,
      Units.val_one, mat2_one, Matrix.mul_one]
  | sr i =>
    rw [quadInducedMat_dihedralTrivial_sr,
      quadSignChar_of_not_mem_ker ℚ dihedralEta mult_zmod2_ofAdd_one_ne_one, Units.val_neg,
      Units.val_one, mat2_mul, mat2_mul]
    exact mat2_ext (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem isNormCompatible_dihedralTrivial_sign :
    IsNormCompatible dihedralTrivialInd (quadSignChar ℚ dihedralEta) := fun h ↦ by
  rw [quadSignChar_of_mem_ker ℚ dihedralEta h.2]
  exact mul_one 1

/-- **Sharpness of Sign Uniqueness**: $\mathrm{Ind}_{C_4}^{D_8} 1$ admits both orthogonal and
symplectic nondegenerate $\eta_{D_8}$-pairings over $\mathbb{Q}$. -/
theorem dihedralTrivial_both_orthogonal_and_symplectic :
    IsOrthogonalPairing (quadInducedRep dihedralTrivialInd) (quadSignChar ℚ dihedralEta)
        (Matrix.of ![![(1 : ℚ), 0], ![0, -1]]) ∧
      IsSymplecticPairing (quadInducedRep dihedralTrivialInd) (quadSignChar ℚ dihedralEta)
        (inducedPairingMat dihedralTrivialInd (quadSignChar ℚ dihedralEta)) := by
  have hdet : IsUnit (Matrix.of ![![(1 : ℚ), 0], ![0, -1]]).det := by
    rw [mat2_det]
    norm_num
  refine ⟨⟨hdet, mat2_ext rfl rfl rfl rfl, fun g ↦ ?_⟩,
    isSymplecticPairing_inducedPairingMat isNormCompatible_dihedralTrivial_sign
      (quadSignChar_t dihedralTrivialInd)⟩
  rw [coe_quadInducedRep]
  cases g with
  | r i =>
    rw [quadInducedMat_dihedralTrivial_r, quadSignChar_of_mem_ker ℚ dihedralEta rfl,
      Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Units.val_one, one_smul]
  | sr i =>
    rw [quadInducedMat_dihedralTrivial_sr,
      quadSignChar_of_not_mem_ker ℚ dihedralEta mult_zmod2_ofAdd_one_ne_one, Units.val_neg,
      Units.val_one, mat2_transpose, mat2_mul, mat2_mul, mat2_smul]
    exact mat2_ext (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Parity homomorphism $\eta_{V_4} : D_8 \to \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$
with Klein-four kernel $V_4 = \{r_0, r_2, sr_0, sr_2\}$. -/
def dihedralKleinEta : DihedralGroup 4 →* Multiplicative (ZMod 2) where
  toFun g := Multiplicative.ofAdd ((dihedralRotIdx g).val : ZMod 2)
  map_one' := by decide
  map_mul' x y := by
    revert x y
    decide

/-- Unit sign $(-1)^b \in K^\times$ attached to a Boolean parity $b$. -/
def boolSignUnit (K : Type*) [CommRing K] (b : Bool) : Kˣ := if b then -1 else 1

private lemma boolSignUnit_xor (K : Type*) [CommRing K] (b₁ b₂ : Bool) :
    boolSignUnit K (xor b₁ b₂) = boolSignUnit K b₁ * boolSignUnit K b₂ := by
  cases b₁
  · cases b₂
    · simp [boolSignUnit]
    · simp [boolSignUnit]
  · cases b₂
    · simp [boolSignUnit]
    · simp [boolSignUnit]

/-- Boolean indicator of rotation index $2 \in \mathbb{Z}/4\mathbb{Z}$ on $D_8$. -/
def kleinIsTwo (g : DihedralGroup 4) : Bool := (dihedralRotIdx g).val == 2

private lemma kleinIsTwo_mul (x y : DihedralGroup 4)
    (hx : x ∈ dihedralKleinEta.ker) (hy : y ∈ dihedralKleinEta.ker) :
    kleinIsTwo (x * y) = xor (kleinIsTwo x) (kleinIsTwo y) := by
  revert x y hx hy
  decide

/-- Rational character $\psi_{V_4} : V_4 \to \mathbb{Q}^\times$ ($r_0, sr_0 \mapsto +1$,
$r_2, sr_2 \mapsto -1$). -/
def dihedralKleinChar : dihedralKleinEta.ker →* ℚˣ where
  toFun h := boolSignUnit ℚ (kleinIsTwo (h : DihedralGroup 4))
  map_one' := rfl
  map_mul' h₁ h₂ := by
    change boolSignUnit ℚ (kleinIsTwo ((h₁ : DihedralGroup 4) * (h₂ : DihedralGroup 4))) = _
    rw [kleinIsTwo_mul _ _ h₁.2 h₂.2, boolSignUnit_xor]

/-- Purely rational ($\mathbb{Q}$) dihedral induction triple realizing
$r_1 \mapsto \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ and
$sr_0 \mapsto \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. -/
def dihedralRationalInd : QuadInduction (DihedralGroup 4) ℚ where
  η := dihedralKleinEta
  t := DihedralGroup.r 1
  ht := rfl
  ψ := dihedralKleinChar

private lemma kleinIsTwo_conj_sr_zero :
    kleinIsTwo ((DihedralGroup.r 1)⁻¹ * DihedralGroup.sr 0 * DihedralGroup.r 1) = true := by
  decide

@[simp] theorem quadInducedMat_dihedralRational_r_one :
    quadInducedMat dihedralRationalInd (DihedralGroup.r 1) =
      Matrix.of ![![(0 : ℚ), -1], ![1, 0]] := by
  change quadInducedMat dihedralRationalInd dihedralRationalInd.t = _
  rw [quadInducedMat_t]
  have hb : kleinIsTwo (dihedralRationalInd.tSq : DihedralGroup 4) = true := by decide
  change Matrix.of ![![(0 : ℚ), (boolSignUnit ℚ (kleinIsTwo _) : ℚ)], ![1, 0]] = _
  rw [hb]
  rfl

@[simp] theorem quadInducedMat_dihedralRational_sr_zero :
    quadInducedMat dihedralRationalInd (DihedralGroup.sr 0) =
      Matrix.of ![![(1 : ℚ), 0], ![0, -1]] := by
  let h : dihedralRationalInd.η.ker := ⟨DihedralGroup.sr 0, rfl⟩
  change quadInducedMat dihedralRationalInd (h : DihedralGroup 4) = _
  rw [quadInducedMat_of_mem]
  change Matrix.of ![![(boolSignUnit ℚ false : ℚ), 0],
    ![0, (boolSignUnit ℚ (kleinIsTwo ((DihedralGroup.r 1)⁻¹ * DihedralGroup.sr 0 *
      DihedralGroup.r 1)) : ℚ)]] = _
  rw [kleinIsTwo_conj_sr_zero]
  rfl

theorem isSchurIrreducible2_dihedralRational :
    IsSchurIrreducible2 (quadInducedRep dihedralRationalInd) := by
  rw [isSchurIrreducible2_quadInducedRep_iff]
  refine ⟨⟨DihedralGroup.sr 0, rfl⟩, fun heq ↦ ?_⟩
  have hval := congr_arg Units.val heq
  change (boolSignUnit ℚ (kleinIsTwo ((DihedralGroup.r 1)⁻¹ * DihedralGroup.sr 0 *
    DihedralGroup.r 1)) : ℚ) = (boolSignUnit ℚ false : ℚ) at hval
  rw [kleinIsTwo_conj_sr_zero] at hval
  change (-1 : ℚ) = 1 at hval
  norm_num at hval

/-- Fourth root of unity $i \in \mathbb{C}^\times$ as an explicit unit. -/
def complexIUnit : ℂˣ where
  val := Complex.I
  inv := -Complex.I
  val_inv := by simp [Complex.I_mul_I]
  inv_val := by simp [Complex.I_mul_I]

private lemma coe_complexIUnit : (complexIUnit : ℂ) = Complex.I := rfl

private lemma complexIUnit_sq : complexIUnit ^ 2 = -1 :=
  Units.ext (by simp [sq, coe_complexIUnit, Complex.I_mul_I])

private lemma complexIUnit_cubed : complexIUnit ^ 3 = -complexIUnit := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, complexIUnit_sq, neg_one_mul]

private lemma complexIUnit_pow_four : complexIUnit ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, complexIUnit_sq, neg_one_sq]

private lemma complexIUnit_pow_zmod4_add (i j : ZMod 4) :
    complexIUnit ^ (i + j).val = complexIUnit ^ i.val * complexIUnit ^ j.val := by
  rw [ZMod.val_add, ← pow_add]
  conv_rhs => rw [(Nat.div_add_mod (i.val + j.val) 4).symm]
  rw [pow_add, pow_mul, complexIUnit_pow_four, one_pow, one_mul]

private lemma complexIUnit_mul_neg_pow (i : ZMod 4) :
    complexIUnit ^ i.val * complexIUnit ^ (-i).val = 1 := by
  rw [← complexIUnit_pow_zmod4_add, add_neg_cancel, ZMod.val_zero, pow_zero]

private lemma complexIUnit_ne_inv : complexIUnit ^ (3 : ℕ) ≠ complexIUnit := fun heq ↦ by
  rw [complexIUnit_cubed] at heq
  exact Complex.I_ne_zero (eq_zero_of_eq_neg two_ne_zero (congr_arg Units.val heq).symm)

/-- Faithful order-$4$ character $\psi_{D_8} : C_4 \to \mathbb{C}^\times$ ($r_k \mapsto i^k$). -/
def dihedralC4Char : dihedralEta.ker →* ℂˣ where
  toFun h := complexIUnit ^ (dihedralRotIdx (h : DihedralGroup 4)).val
  map_one' := rfl
  map_mul' h₁ h₂ := by
    have hidx : dihedralRotIdx ((h₁ : DihedralGroup 4) * (h₂ : DihedralGroup 4)) =
        dihedralRotIdx (h₁ : DihedralGroup 4) + dihedralRotIdx (h₂ : DihedralGroup 4) := by
      rcases h₁ with ⟨x₁, hx₁⟩
      rcases h₂ with ⟨x₂, hx₂⟩
      revert x₁ x₂ hx₁ hx₂
      decide
    change complexIUnit ^ (dihedralRotIdx ((h₁ : DihedralGroup 4) * (h₂ : DihedralGroup 4))).val = _
    rw [hidx]
    exact complexIUnit_pow_zmod4_add _ _

/-- Complex cyclic-$C_4$ induction triple $\mathrm{Ind}_{C_4}^{D_8} \psi_{D_8}$. -/
def dihedralComplexInd : QuadInduction (DihedralGroup 4) ℂ where
  η := dihedralEta
  t := DihedralGroup.sr 0
  ht := rfl
  ψ := dihedralC4Char

theorem dihedralComplex_psi_tSq :
    dihedralComplexInd.ψ dihedralComplexInd.tSq = 1 := by
  rw [show dihedralComplexInd.tSq = 1 from
    Subtype.ext (by simp [QuadInduction.tSq, dihedralComplexInd, sq]), map_one]

private lemma dihedralComplex_tConj_r (i : ZMod 4) :
    dihedralComplexInd.tConj ⟨DihedralGroup.r i, rfl⟩ = ⟨DihedralGroup.r (-i), rfl⟩ :=
  Subtype.ext (by
    change (DihedralGroup.sr 0)⁻¹ * DihedralGroup.r i * DihedralGroup.sr 0 = DihedralGroup.r (-i)
    simp)

@[simp] theorem quadInducedMat_dihedralComplex_r_one :
    quadInducedMat dihedralComplexInd (DihedralGroup.r 1) =
      Matrix.of ![![Complex.I, 0], ![0, -Complex.I]] := by
  let h : dihedralComplexInd.η.ker := ⟨DihedralGroup.r 1, rfl⟩
  change quadInducedMat dihedralComplexInd (h : DihedralGroup 4) = _
  rw [quadInducedMat_of_mem, dihedralComplex_tConj_r, show dihedralComplexInd.ψ h = complexIUnit
    from pow_one complexIUnit, show dihedralComplexInd.ψ ⟨DihedralGroup.r (-1), rfl⟩ =
      -complexIUnit from complexIUnit_cubed, Units.val_neg, coe_complexIUnit]

@[simp] theorem quadInducedMat_dihedralComplex_sr_zero :
    quadInducedMat dihedralComplexInd (DihedralGroup.sr 0) =
      Matrix.of ![![(0 : ℂ), 1], ![1, 0]] := by
  change quadInducedMat dihedralComplexInd dihedralComplexInd.t = _
  rw [quadInducedMat_t, dihedralComplex_psi_tSq, Units.val_one]

theorem quadInducedDet_dihedralComplex_sr_zero :
    quadInducedDet dihedralComplexInd (DihedralGroup.sr 0) = -1 := by
  change quadInducedDet dihedralComplexInd dihedralComplexInd.t = -1
  rw [quadInducedDet_t, dihedralComplex_psi_tSq]

theorem isSchurIrreducible2_dihedralComplex :
    IsSchurIrreducible2 (quadInducedRep dihedralComplexInd) := by
  rw [isSchurIrreducible2_quadInducedRep_iff]
  refine ⟨⟨DihedralGroup.r 1, rfl⟩, ?_⟩
  rw [dihedralComplex_tConj_r]
  change complexIUnit ^ 3 ≠ complexIUnit ^ 1
  rw [pow_one]
  exact complexIUnit_ne_inv

theorem isNormCompatible_dihedralComplex_one :
    IsNormCompatible dihedralComplexInd 1 := fun h ↦ by
  have hr : h = ⟨DihedralGroup.r (dihedralRotIdx (h : DihedralGroup 4)), rfl⟩ :=
    Subtype.ext (dihedral_eq_r_of_mem_ker h)
  rw [hr, MonoidHom.one_apply, dihedralComplex_tConj_r]
  exact complexIUnit_mul_neg_pow _

theorem isNormCompatible_dihedralComplex_sign :
    IsNormCompatible dihedralComplexInd (quadSignChar ℂ dihedralEta) := fun h ↦ by
  rw [quadSignChar_of_mem_ker ℂ dihedralEta h.2, ← MonoidHom.one_apply (1 : DihedralGroup 4 →* ℂˣ)]
  exact isNormCompatible_dihedralComplex_one h

theorem isMultiplierInvariantForm_dihedralComplex_one :
    IsMultiplierInvariantForm (quadInducedRep dihedralComplexInd) 1
      (inducedPairingMat dihedralComplexInd 1) :=
  isMultiplierInvariantForm_inducedPairingMat isNormCompatible_dihedralComplex_one

/-- **Regime 1 — $(D_8, \mu = 1)$**: Schur-irreducible, **orthogonal** ($\kappa = +1$,
CHT multiplier $\nu(r(c)) = -1$), with no symplectic $1$-invariant pairing. -/
theorem dihedral_trivialMultiplier_orthogonal_regime :
    inducedSign dihedralComplexInd 1 = 1 ∧
      IsOrthogonalPairing (quadInducedRep dihedralComplexInd) 1
        (inducedPairingMat dihedralComplexInd 1) ∧
      chtConjMultiplier dihedralComplexInd 1 = -1 ∧
      ¬ ∃ M : Matrix (Fin 2) (Fin 2) ℂ,
          IsSymplecticPairing (quadInducedRep dihedralComplexInd) 1 M := by
  have hpos : (1 : DihedralGroup 4 →* ℂˣ) dihedralComplexInd.t =
      dihedralComplexInd.ψ dihedralComplexInd.tSq := by
    rw [dihedralComplex_psi_tSq, MonoidHom.one_apply]
  have hκ : inducedSign dihedralComplexInd 1 = 1 :=
    (inducedSign_eq_one_iff dihedralComplexInd 1).mpr hpos
  refine ⟨hκ, isOrthogonalPairing_inducedPairingMat isNormCompatible_dihedralComplex_one hpos,
    (chtConjMultiplier_eq_neg_one_iff dihedralComplexInd 1).mpr hpos, ?_⟩
  rw [symplectic_pairing_iff_mu_t_eq_neg two_ne_zero isSchurIrreducible2_dihedralComplex
    isNormCompatible_dihedralComplex_one, dihedralComplex_psi_tSq, MonoidHom.one_apply]
  exact units_one_ne_neg_one

/-- **Regime 2 — $(D_8, \mu = \eta_{D_8})$**: Schur-irreducible, **symplectic** ($\kappa = -1$,
CHT multiplier $\nu(r(c)) = +1$), with no orthogonal $\eta_{D_8}$-invariant pairing. -/
theorem dihedral_signMultiplier_symplectic_regime :
    inducedSign dihedralComplexInd (quadSignChar ℂ dihedralEta) = -1 ∧
      IsSymplecticPairing (quadInducedRep dihedralComplexInd) (quadSignChar ℂ dihedralEta)
        (inducedPairingMat dihedralComplexInd (quadSignChar ℂ dihedralEta)) ∧
      chtConjMultiplier dihedralComplexInd (quadSignChar ℂ dihedralEta) = 1 ∧
      ¬ ∃ M : Matrix (Fin 2) (Fin 2) ℂ,
          IsOrthogonalPairing (quadInducedRep dihedralComplexInd)
            (quadSignChar ℂ dihedralEta) M := by
  have ht : quadSignChar ℂ dihedralEta dihedralComplexInd.t = -1 :=
    quadSignChar_t dihedralComplexInd
  have hneg : quadSignChar ℂ dihedralEta dihedralComplexInd.t =
      -dihedralComplexInd.ψ dihedralComplexInd.tSq := by rw [dihedralComplex_psi_tSq, ht]
  have hκ : inducedSign dihedralComplexInd (quadSignChar ℂ dihedralEta) = -1 :=
    (inducedSign_eq_neg_one_iff dihedralComplexInd _).mpr hneg
  refine ⟨hκ, isSymplecticPairing_inducedPairingMat isNormCompatible_dihedralComplex_sign hneg,
    (chtConjMultiplier_eq_one_iff dihedralComplexInd _).mpr hneg, ?_⟩
  rw [orthogonal_pairing_iff_mu_t_eq two_ne_zero isSchurIrreducible2_dihedralComplex
    isNormCompatible_dihedralComplex_sign, dihedralComplex_psi_tSq, ht]
  exact units_one_ne_neg_one.symm

end DihedralEight

/-! ### Part 8: Quaternion $Q_8$ $\mathrm{SL}_2(\mathbb{C})$ embedding and regimes 3 & 4 -/

section QuaternionEight

/-- Index-$2$ homomorphism $\eta_{Q_8} : Q_8 \to \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$
with cyclic-$C_4$ kernel $\{a_i\}$. -/
def quaternionEta : QuaternionGroup 2 →* Multiplicative (ZMod 2) where
  toFun
    | QuaternionGroup.a _ => 1
    | QuaternionGroup.xa _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' x y := by
    revert x y
    decide

/-- Underlying $\mathbb{Z}/4\mathbb{Z}$ index of an element of $Q_8$. -/
def quaternionRotIdx : QuaternionGroup 2 → ZMod 4
  | QuaternionGroup.a i => i
  | QuaternionGroup.xa i => i

private lemma quaternion_eq_a_of_mem_ker (h : quaternionEta.ker) :
    (h : QuaternionGroup 2) = QuaternionGroup.a (quaternionRotIdx (h : QuaternionGroup 2)) := by
  rcases h with ⟨i | i, hi⟩
  · rfl
  · exact False.elim (mult_zmod2_ofAdd_one_ne_one hi)

private lemma quaternion_conj_a (i : ZMod 4) :
    (QuaternionGroup.xa 0 : QuaternionGroup 2)⁻¹ * QuaternionGroup.a i * QuaternionGroup.xa 0 =
      QuaternionGroup.a (-i) := by
  revert i
  decide

/-- Faithful order-$4$ character $\psi_{Q_8} : C_4 \to \mathbb{C}^\times$ ($a_k \mapsto i^k$). -/
def quaternionC4Char : quaternionEta.ker →* ℂˣ where
  toFun h := complexIUnit ^ (quaternionRotIdx (h : QuaternionGroup 2)).val
  map_one' := rfl
  map_mul' h₁ h₂ := by
    have hidx : quaternionRotIdx ((h₁ : QuaternionGroup 2) * (h₂ : QuaternionGroup 2)) =
        quaternionRotIdx (h₁ : QuaternionGroup 2) + quaternionRotIdx (h₂ : QuaternionGroup 2) := by
      rcases h₁ with ⟨x₁, hx₁⟩
      rcases h₂ with ⟨x₂, hx₂⟩
      revert x₁ x₂ hx₁ hx₂
      decide
    change complexIUnit ^ (quaternionRotIdx ((h₁ : QuaternionGroup 2) *
      (h₂ : QuaternionGroup 2))).val = _
    rw [hidx]
    exact complexIUnit_pow_zmod4_add _ _

/-- Complex cyclic-$C_4$ quaternion induction triple $\mathrm{Ind}_{C_4}^{Q_8} \psi_{Q_8}$ over
$\mathbb{C}$ with quaternionic coset generator $j = xa_0$ ($j^2 = a_2 = -1$). -/
def quaternionComplexInd : QuadInduction (QuaternionGroup 2) ℂ where
  η := quaternionEta
  t := QuaternionGroup.xa 0
  ht := rfl
  ψ := quaternionC4Char

/-- Key quaternionic obstruction: $j^2 = a_2$ maps under $\psi_{Q_8}$ to $i^2 = -1$. -/
theorem quaternionComplex_psi_tSq :
    quaternionComplexInd.ψ quaternionComplexInd.tSq = -1 := by
  rw [show quaternionComplexInd.tSq = ⟨QuaternionGroup.a 2, rfl⟩ from
    Subtype.ext (QuaternionGroup.xa_sq 0)]
  exact complexIUnit_sq

private lemma quaternionComplex_tConj_a (i : ZMod 4) :
    quaternionComplexInd.tConj ⟨QuaternionGroup.a i, rfl⟩ = ⟨QuaternionGroup.a (-i), rfl⟩ :=
  Subtype.ext (quaternion_conj_a i)

@[simp] theorem quadInducedMat_quaternionComplex_a_one :
    quadInducedMat quaternionComplexInd (QuaternionGroup.a 1) =
      Matrix.of ![![Complex.I, 0], ![0, -Complex.I]] := by
  let h : quaternionComplexInd.η.ker := ⟨QuaternionGroup.a 1, rfl⟩
  change quadInducedMat quaternionComplexInd (h : QuaternionGroup 2) = _
  rw [quadInducedMat_of_mem, quaternionComplex_tConj_a,
    show quaternionComplexInd.ψ h = complexIUnit from pow_one complexIUnit,
    show quaternionComplexInd.ψ ⟨QuaternionGroup.a (-1), rfl⟩ = -complexIUnit from
      complexIUnit_cubed, Units.val_neg, coe_complexIUnit]

@[simp] theorem quadInducedMat_quaternionComplex_xa_zero :
    quadInducedMat quaternionComplexInd (QuaternionGroup.xa 0) =
      Matrix.of ![![(0 : ℂ), -1], ![1, 0]] := by
  change quadInducedMat quaternionComplexInd quaternionComplexInd.t = _
  rw [quadInducedMat_t, quaternionComplex_psi_tSq, Units.val_neg, Units.val_one]

theorem isSchurIrreducible2_quaternionComplex :
    IsSchurIrreducible2 (quadInducedRep quaternionComplexInd) := by
  rw [isSchurIrreducible2_quadInducedRep_iff]
  refine ⟨⟨QuaternionGroup.a 1, rfl⟩, ?_⟩
  rw [quaternionComplex_tConj_a]
  change complexIUnit ^ 3 ≠ complexIUnit ^ 1
  rw [pow_one]
  exact complexIUnit_ne_inv

theorem isNormCompatible_quaternionComplex_one :
    IsNormCompatible quaternionComplexInd 1 := fun h ↦ by
  have ha : h = ⟨QuaternionGroup.a (quaternionRotIdx (h : QuaternionGroup 2)), rfl⟩ :=
    Subtype.ext (quaternion_eq_a_of_mem_ker h)
  rw [ha, MonoidHom.one_apply, quaternionComplex_tConj_a]
  exact complexIUnit_mul_neg_pow _

theorem isNormCompatible_quaternionComplex_sign :
    IsNormCompatible quaternionComplexInd (quadSignChar ℂ quaternionEta) := fun h ↦ by
  rw [quadSignChar_of_mem_ker ℂ quaternionEta h.2,
    ← MonoidHom.one_apply (1 : QuaternionGroup 2 →* ℂˣ)]
  exact isNormCompatible_quaternionComplex_one h

theorem isMultiplierInvariantForm_quaternionComplex_one :
    IsMultiplierInvariantForm (quadInducedRep quaternionComplexInd) 1
      (inducedPairingMat quaternionComplexInd 1) :=
  isMultiplierInvariantForm_inducedPairingMat isNormCompatible_quaternionComplex_one

/-- Every matrix in $\mathrm{Ind}_{C_4}^{Q_8} \psi_{Q_8}(Q_8)$ has unit determinant $1$. -/
theorem quadInducedDet_quaternionComplex_eq_one :
    quadInducedDet quaternionComplexInd = 1 := by
  ext g
  cases g with
  | a i =>
    let h : quaternionComplexInd.η.ker := ⟨QuaternionGroup.a i, rfl⟩
    change (quadInducedDet quaternionComplexInd (h : QuaternionGroup 2) : ℂ) = 1
    rw [quadInducedDet_mem, isNormCompatible_quaternionComplex_one h]
    rfl
  | xa i =>
    let h : quaternionComplexInd.η.ker := ⟨QuaternionGroup.a i, rfl⟩
    rw [show QuaternionGroup.xa i = quaternionComplexInd.t * (h : QuaternionGroup 2) by
      change QuaternionGroup.xa i = QuaternionGroup.xa 0 * QuaternionGroup.a i
      simp, map_mul, quadInducedDet_t, quaternionComplex_psi_tSq, neg_neg, one_mul,
      quadInducedDet_mem, isNormCompatible_quaternionComplex_one h]
    rfl

theorem det_quadInducedMat_quaternionComplex (g : QuaternionGroup 2) :
    (quadInducedMat quaternionComplexInd g).det = 1 := by
  rw [← coe_quadInducedDet, quadInducedDet_quaternionComplex_eq_one]
  rfl

/-- Faithful embedding $Q_8 \hookrightarrow \mathrm{SL}_2(\mathbb{C})$ induced by
$\psi_{Q_8} : C_4 \to \mathbb{C}^\times$. -/
def quaternionSL2Rep : QuaternionGroup 2 →* Matrix.SpecialLinearGroup (Fin 2) ℂ where
  toFun g := ⟨quadInducedMat quaternionComplexInd g, det_quadInducedMat_quaternionComplex g⟩
  map_one' := Subtype.ext (quadInducedMat_one quaternionComplexInd)
  map_mul' g₁ g₂ := Subtype.ext (quadInducedMat_mul quaternionComplexInd g₁ g₂)

theorem quaternionSL2Rep_xa_zero :
    (quaternionSL2Rep (QuaternionGroup.xa 0) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.of ![![(0 : ℂ), -1], ![1, 0]] :=
  quadInducedMat_quaternionComplex_xa_zero

/-- Injectivity of $Q_8 \hookrightarrow \mathrm{SL}_2(\mathbb{C})$. -/
theorem injective_quaternionSL2Rep : Function.Injective quaternionSL2Rep := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro g hg
  rw [MonoidHom.mem_ker] at hg
  have hmat : quadInducedMat quaternionComplexInd g = 1 := congr_arg Subtype.val hg
  cases g with
  | a i =>
    let h : quaternionComplexInd.η.ker := ⟨QuaternionGroup.a i, rfl⟩
    change quadInducedMat quaternionComplexInd (h : QuaternionGroup 2) = 1 at hmat
    rw [quadInducedMat_of_mem] at hmat
    have h00_val : (quaternionComplexInd.ψ h : ℂ) = 1 := by
      simpa using congr_fun (congr_fun hmat 0) 0
    have h00 : complexIUnit ^ (i : ZMod 4).val = 1 := Units.ext h00_val
    match hv : (i : ZMod 4).val, ZMod.val_lt i with
    | 0, _ =>
      rw [ZMod.val_injective 4 (hv.trans (ZMod.val_zero (n := 4)).symm), QuaternionGroup.a_zero]
    | 1, _ =>
      rw [hv, pow_one] at h00
      exact False.elim (units_one_ne_neg_one (by rw [← complexIUnit_sq, h00, one_pow]))
    | 2, _ =>
      rw [hv, complexIUnit_sq] at h00
      exact False.elim (units_one_ne_neg_one h00.symm)
    | 3, _ =>
      rw [hv, complexIUnit_cubed] at h00
      exact False.elim (units_one_ne_neg_one
        (by rw [← complexIUnit_sq, ← neg_sq, h00, one_pow]))
    | n + 4, hlt => omega
  | xa i =>
    exfalso
    rw [quadInducedMat_of_not_mem quaternionComplexInd mult_zmod2_ofAdd_one_ne_one] at hmat
    have h10 := congr_fun (congr_fun hmat 1) 0
    simp at h10

/-- **Regime 3 — $(Q_8, \mu = 1)$**: Schur-irreducible ($\mathrm{SL}_2(\mathbb{C})$ embedding),
**symplectic** ($\kappa = -1$, CHT multiplier $\nu(r(c)) = +1$), with no orthogonal
$1$-invariant pairing. -/
theorem quaternion_trivialMultiplier_symplectic_regime :
    inducedSign quaternionComplexInd 1 = -1 ∧
      IsSymplecticPairing (quadInducedRep quaternionComplexInd) 1
        (inducedPairingMat quaternionComplexInd 1) ∧
      chtConjMultiplier quaternionComplexInd 1 = 1 ∧
      ¬ ∃ M : Matrix (Fin 2) (Fin 2) ℂ,
          IsOrthogonalPairing (quadInducedRep quaternionComplexInd) 1 M := by
  have hneg : (1 : QuaternionGroup 2 →* ℂˣ) quaternionComplexInd.t =
      -quaternionComplexInd.ψ quaternionComplexInd.tSq := by
    rw [quaternionComplex_psi_tSq, neg_neg, MonoidHom.one_apply]
  refine ⟨(inducedSign_eq_neg_one_iff quaternionComplexInd 1).mpr hneg,
    isSymplecticPairing_inducedPairingMat isNormCompatible_quaternionComplex_one hneg,
    (chtConjMultiplier_eq_one_iff quaternionComplexInd 1).mpr hneg, ?_⟩
  rw [orthogonal_pairing_iff_mu_t_eq two_ne_zero isSchurIrreducible2_quaternionComplex
    isNormCompatible_quaternionComplex_one, quaternionComplex_psi_tSq, MonoidHom.one_apply]
  exact units_one_ne_neg_one

/-- **Regime 4 — $(Q_8, \mu = \eta_{Q_8})$**: Schur-irreducible, **orthogonal** ($\kappa = +1$,
CHT multiplier $\nu(r(c)) = -1$), with no symplectic $\eta_{Q_8}$-invariant pairing. -/
theorem quaternion_signMultiplier_orthogonal_regime :
    inducedSign quaternionComplexInd (quadSignChar ℂ quaternionEta) = 1 ∧
      IsOrthogonalPairing (quadInducedRep quaternionComplexInd) (quadSignChar ℂ quaternionEta)
        (inducedPairingMat quaternionComplexInd (quadSignChar ℂ quaternionEta)) ∧
      chtConjMultiplier quaternionComplexInd (quadSignChar ℂ quaternionEta) = -1 ∧
      ¬ ∃ M : Matrix (Fin 2) (Fin 2) ℂ,
          IsSymplecticPairing (quadInducedRep quaternionComplexInd)
            (quadSignChar ℂ quaternionEta) M := by
  have ht : quadSignChar ℂ quaternionEta quaternionComplexInd.t = -1 :=
    quadSignChar_t quaternionComplexInd
  have hpos : quadSignChar ℂ quaternionEta quaternionComplexInd.t =
      quaternionComplexInd.ψ quaternionComplexInd.tSq := by rw [quaternionComplex_psi_tSq, ht]
  refine ⟨(inducedSign_eq_one_iff quaternionComplexInd _).mpr hpos,
    isOrthogonalPairing_inducedPairingMat isNormCompatible_quaternionComplex_sign hpos,
    (chtConjMultiplier_eq_neg_one_iff quaternionComplexInd _).mpr hpos, ?_⟩
  rw [symplectic_pairing_iff_mu_t_eq_neg two_ne_zero isSchurIrreducible2_quaternionComplex
    isNormCompatible_quaternionComplex_sign, quaternionComplex_psi_tSq, neg_neg, ht]
  exact units_one_ne_neg_one.symm

/-- **Master Four-Regime Dihedral vs. Quaternionic Sign Dichotomy**: reversing the central
extension class from $t^2 = 1$ ($D_8$) to $j^2 = -1$ ($Q_8$) inverts the orthogonal/symplectic
duality sign $\kappa = \mu(t)^{-1}\psi(t^2)$ across both $\mu = 1$ and $\mu = \eta$. -/
theorem dihedral_quaternion_four_regime_dichotomy :
    (inducedSign dihedralComplexInd 1 = 1 ∧
        IsOrthogonalPairing (quadInducedRep dihedralComplexInd) 1
          (inducedPairingMat dihedralComplexInd 1)) ∧
      (inducedSign dihedralComplexInd (quadSignChar ℂ dihedralEta) = -1 ∧
        IsSymplecticPairing (quadInducedRep dihedralComplexInd) (quadSignChar ℂ dihedralEta)
          (inducedPairingMat dihedralComplexInd (quadSignChar ℂ dihedralEta))) ∧
      (inducedSign quaternionComplexInd 1 = -1 ∧
        IsSymplecticPairing (quadInducedRep quaternionComplexInd) 1
          (inducedPairingMat quaternionComplexInd 1)) ∧
      (inducedSign quaternionComplexInd (quadSignChar ℂ quaternionEta) = 1 ∧
        IsOrthogonalPairing (quadInducedRep quaternionComplexInd) (quadSignChar ℂ quaternionEta)
          (inducedPairingMat quaternionComplexInd (quadSignChar ℂ quaternionEta))) :=
  ⟨⟨dihedral_trivialMultiplier_orthogonal_regime.1,
      dihedral_trivialMultiplier_orthogonal_regime.2.1⟩,
    ⟨dihedral_signMultiplier_symplectic_regime.1, dihedral_signMultiplier_symplectic_regime.2.1⟩,
    ⟨quaternion_trivialMultiplier_symplectic_regime.1,
      quaternion_trivialMultiplier_symplectic_regime.2.1⟩,
    ⟨quaternion_signMultiplier_orthogonal_regime.1,
      quaternion_signMultiplier_orthogonal_regime.2.1⟩⟩

end QuaternionEight

end GaloisRepresentations.BellaicheSignDichotomy.DihedralQuaternionSigns
