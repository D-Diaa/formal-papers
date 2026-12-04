module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.NumberTheory.BinaryQuadraticForm.OfMatrix
public import TauCeti.NumberTheory.BinaryQuadraticForm.Reflection
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

import Mathlib.Tactic.LinearCombination

/-!
# Projective Line over $\mathbb{Z}/N\mathbb{Z}$ and Modular Quadratic Zero Counts

This module constructs the finite projective line $\mathbb{P}^1(\mathbb{Z}/N\mathbb{Z})$ and its
$\mathrm{GL}_2(\mathbb{Z}/N\mathbb{Z})$ action, identifies left cosets
$\mathrm{SL}_2(\mathbb{Z}) / \Gamma_0(N)$ and right cosets $\Gamma_0(N) \backslash
\mathrm{SL}_2(\mathbb{Z})$ with $\mathbb{P}^1(\mathbb{Z}/N\mathbb{Z})$, defines the projective
quadratic zero count `ModularForm.projLineQuadZeros` ($\Phi_N(f)$) of an integral binary quadratic
form modulo $N$, proves its $\mathrm{SL}_2(\mathbb{Z})$- and reflection-invariance, and establishes
(via `ModularForm.det_adjugate_fin_two_int`) the fixed-point trace identity
$$\#\{L \in \mathbb{P}^1(\mathbb{Z}/N\mathbb{Z}) : L \cdot \mathrm{adj}(M) = L\} = \Phi_N(Q_M)$$
for every $2 \times 2$ integer matrix $M$ with $\det M \in (\mathbb{Z}/N\mathbb{Z})^\times$.
-/

public section

open CongruenceSubgroup Finset Matrix Matrix.SpecialLinearGroup ModularGroup MulAction TauCeti
open scoped MatrixGroups

namespace ModularForm

/-- Admissible pairs `(x, y) ∈ (ZMod N)²` generating the unit ideal: `∃ a b, a * x + b * y = 1`. -/
abbrev AdmissiblePair (N : ℕ) : Type :=
  {v : ZMod N × ZMod N // ∃ a b : ZMod N, a * v.1 + b * v.2 = 1}

instance instSMulUnitsAdmissiblePair (N : ℕ) : SMul (ZMod N)ˣ (AdmissiblePair N) where
  smul u v := ⟨((u : ZMod N) * v.1.1, (u : ZMod N) * v.1.2), by
    obtain ⟨a, b, hab⟩ := v.2
    refine ⟨a * (↑u⁻¹ : ZMod N), b * (↑u⁻¹ : ZMod N), ?_⟩
    have hu : (↑u⁻¹ : ZMod N) * (u : ZMod N) = 1 := Units.inv_mul u
    calc a * (↑u⁻¹ : ZMod N) * ((u : ZMod N) * v.1.1) +
            b * (↑u⁻¹ : ZMod N) * ((u : ZMod N) * v.1.2)
        = (a * v.1.1 + b * v.1.2) * ((↑u⁻¹ : ZMod N) * (u : ZMod N)) := by ring
      _ = 1 := by rw [hab, hu, mul_one]⟩

@[simp]
private lemma smul_fst_admissiblePair {N : ℕ} (u : (ZMod N)ˣ) (v : AdmissiblePair N) :
    (u • v).1.1 = (u : ZMod N) * v.1.1 :=
  rfl

@[simp]
private lemma smul_snd_admissiblePair {N : ℕ} (u : (ZMod N)ˣ) (v : AdmissiblePair N) :
    (u • v).1.2 = (u : ZMod N) * v.1.2 :=
  rfl

instance instMulActionUnitsAdmissiblePair (N : ℕ) : MulAction (ZMod N)ˣ (AdmissiblePair N) where
  one_smul v := Subtype.ext (Prod.ext (by simp) (by simp))
  mul_smul u₁ u₂ v := Subtype.ext (Prod.ext (by simp [mul_assoc]) (by simp [mul_assoc]))

/-- The projective line $\mathbb{P}^1(\mathbb{Z}/N\mathbb{Z})$, defined as the quotient of
`AdmissiblePair N` by scalar multiplication of `(ZMod N)ˣ`. -/
abbrev ProjLineZMod (N : ℕ) : Type :=
  orbitRel.Quotient (ZMod N)ˣ (AdmissiblePair N)

instance instDecidableRelOrbitAdmissiblePair (N : ℕ) [NeZero N] :
    DecidableRel (orbitRel (ZMod N)ˣ (AdmissiblePair N)).r := fun x y ↦
  decidable_of_iff (∃ u b : ZMod N, u * b = 1 ∧ u * y.1.1 = x.1.1 ∧ u * y.1.2 = x.1.2) <| by
    rw [orbitRel_apply]
    constructor
    · rintro ⟨u, b, hub, h1, h2⟩
      exact ⟨⟨u, b, hub, by rw [mul_comm]; exact hub⟩, Subtype.ext (Prod.ext h1 h2)⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u, ↑u⁻¹, Units.mul_inv u, rfl, rfl⟩

instance instDecidableEqProjLineZMod (N : ℕ) [NeZero N] : DecidableEq (ProjLineZMod N) :=
  Quotient.decidableEq (d := instDecidableRelOrbitAdmissiblePair N)

instance instFintypeProjLineZMod (N : ℕ) [NeZero N] : Fintype (ProjLineZMod N) :=
  @Quotient.fintype _ _ (orbitRel (ZMod N)ˣ (AdmissiblePair N))
    (instDecidableRelOrbitAdmissiblePair N)

/-- Construct an element of `ProjLineZMod N` from an admissible pair. -/
@[expose]
def ProjLineZMod.mk {N : ℕ} (v : AdmissiblePair N) : ProjLineZMod N :=
  Quotient.mk'' v

/-- Unfolding identity for `TauCeti.ProjLineZMod.mk`. -/
theorem ProjLineZMod.mk_def {N : ℕ} (v : AdmissiblePair N) :
    ProjLineZMod.mk v = Quotient.mk'' v :=
  rfl

/-- Two admissible pairs represent the same point of `ProjLineZMod N` iff they differ by a unit. -/
theorem ProjLineZMod.mk_eq_mk_iff {N : ℕ} {v w : AdmissiblePair N} :
    ProjLineZMod.mk v = ProjLineZMod.mk w ↔ ∃ u : (ZMod N)ˣ, u • w = v := by
  rw [ProjLineZMod.mk_def, ProjLineZMod.mk_def]
  exact Quotient.eq''.trans orbitRel_apply

/-- Right multiplication of an admissible pair `(x, y)` by `g ∈ GL(2, ZMod N)`:
`(x, y) ↦ (x * g₀₀ + y * g₁₀, x * g₀₁ + y * g₁₁)`. -/
@[expose]
def AdmissiblePair.mulGL {N : ℕ} (v : AdmissiblePair N) (g : GL (Fin 2) (ZMod N)) :
    AdmissiblePair N :=
  ⟨(v.1.1 * g.val 0 0 + v.1.2 * g.val 1 0, v.1.1 * g.val 0 1 + v.1.2 * g.val 1 1), by
    obtain ⟨a, b, hab⟩ := v.2
    refine ⟨a * g.inv 0 0 + b * g.inv 0 1, a * g.inv 1 0 + b * g.inv 1 1, ?_⟩
    have hmul := g.val_inv
    have h00 : g.val 0 0 * g.inv 0 0 + g.val 0 1 * g.inv 1 0 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod N) ↦ A 0 0) hmul
    have h01 : g.val 0 0 * g.inv 0 1 + g.val 0 1 * g.inv 1 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod N) ↦ A 0 1) hmul
    have h10 : g.val 1 0 * g.inv 0 0 + g.val 1 1 * g.inv 1 0 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod N) ↦ A 1 0) hmul
    have h11 : g.val 1 0 * g.inv 0 1 + g.val 1 1 * g.inv 1 1 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod N) ↦ A 1 1) hmul
    calc (a * g.inv 0 0 + b * g.inv 0 1) * (v.1.1 * g.val 0 0 + v.1.2 * g.val 1 0) +
            (a * g.inv 1 0 + b * g.inv 1 1) * (v.1.1 * g.val 0 1 + v.1.2 * g.val 1 1)
        = a * v.1.1 * (g.val 0 0 * g.inv 0 0 + g.val 0 1 * g.inv 1 0) +
            b * v.1.1 * (g.val 0 0 * g.inv 0 1 + g.val 0 1 * g.inv 1 1) +
            a * v.1.2 * (g.val 1 0 * g.inv 0 0 + g.val 1 1 * g.inv 1 0) +
            b * v.1.2 * (g.val 1 0 * g.inv 0 1 + g.val 1 1 * g.inv 1 1) := by ring
      _ = a * v.1.1 + b * v.1.2 := by rw [h00, h01, h10, h11]; ring
      _ = 1 := hab⟩

theorem AdmissiblePair.mulGL_fst {N : ℕ} (v : AdmissiblePair N) (g : GL (Fin 2) (ZMod N)) :
    (v.mulGL g).1.1 = v.1.1 * g.val 0 0 + v.1.2 * g.val 1 0 :=
  rfl

theorem AdmissiblePair.mulGL_snd {N : ℕ} (v : AdmissiblePair N) (g : GL (Fin 2) (ZMod N)) :
    (v.mulGL g).1.2 = v.1.1 * g.val 0 1 + v.1.2 * g.val 1 1 :=
  rfl

/-- Right action `(L, g) ↦ L · g` of `GL(2, ZMod N)` on `ProjLineZMod N`. -/
@[expose]
def ProjLineZMod.mulGL {N : ℕ} (L : ProjLineZMod N) (g : GL (Fin 2) (ZMod N)) : ProjLineZMod N :=
  Quotient.liftOn' L (fun v ↦ ProjLineZMod.mk (v.mulGL g)) fun v w h ↦ by
    obtain ⟨u, rfl⟩ := orbitRel_apply.mp h
    refine ProjLineZMod.mk_eq_mk_iff.mpr ⟨u, Subtype.ext (Prod.ext ?_ ?_)⟩ <;>
      (simp [AdmissiblePair.mulGL]; ring)

@[simp]
theorem ProjLineZMod.mulGL_mk {N : ℕ} (v : AdmissiblePair N) (g : GL (Fin 2) (ZMod N)) :
    (ProjLineZMod.mk v).mulGL g = ProjLineZMod.mk (v.mulGL g) :=
  rfl

@[simp]
theorem ProjLineZMod.mulGL_one {N : ℕ} (L : ProjLineZMod N) :
    L.mulGL 1 = L := by
  induction L using Quotient.inductionOn' with | h v =>
  rw [← ProjLineZMod.mk_def, ProjLineZMod.mulGL_mk]
  apply congrArg ProjLineZMod.mk
  refine Subtype.ext (Prod.ext ?_ ?_) <;> simp [AdmissiblePair.mulGL]

theorem ProjLineZMod.mulGL_mul {N : ℕ} (L : ProjLineZMod N) (g₁ g₂ : GL (Fin 2) (ZMod N)) :
    L.mulGL (g₁ * g₂) = (L.mulGL g₁).mulGL g₂ := by
  induction L using Quotient.inductionOn' with | h v =>
  rw [← ProjLineZMod.mk_def, ProjLineZMod.mulGL_mk]
  apply congrArg ProjLineZMod.mk
  refine Subtype.ext (Prod.ext ?_ ?_) <;>
    simp [AdmissiblePair.mulGL, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

@[simp]
theorem ProjLineZMod.mulGL_neg {N : ℕ} (L : ProjLineZMod N) (g : GL (Fin 2) (ZMod N)) :
    L.mulGL (-g) = L.mulGL g := by
  induction L using Quotient.inductionOn' with | h v =>
  rw [← ProjLineZMod.mk_def]
  refine ProjLineZMod.mk_eq_mk_iff.mpr ⟨-1, Subtype.ext (Prod.ext ?_ ?_)⟩ <;>
    (simp [AdmissiblePair.mulGL]; ring)

/-- Lift an integral `2 × 2` matrix whose determinant is a unit modulo `N` to `GL(2, ZMod N)`. -/
@[expose]
noncomputable def intMatToGL {N : ℕ} (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : IsUnit ((M.det : ℤ) : ZMod N)) : GL (Fin 2) (ZMod N) :=
  Matrix.GeneralLinearGroup.mk'' (M.map (Int.cast : ℤ → ZMod N)) <| by
    have hd : (M.map (Int.cast : ℤ → ZMod N)).det = ((M.det : ℤ) : ZMod N) := by
      rw [Matrix.det_fin_two, Matrix.det_fin_two]; push_cast; rfl
    rwa [hd]

@[simp]
theorem coe_intMatToGL {N : ℕ} (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : IsUnit ((M.det : ℤ) : ZMod N)) :
    ((intMatToGL M hdet : GL (Fin 2) (ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N)) =
      M.map (Int.cast : ℤ → ZMod N) := by
  simp [intMatToGL]

theorem intMatToGL_mul {N : ℕ} (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ)
    (h₁ : IsUnit ((M₁.det : ℤ) : ZMod N)) (h₂ : IsUnit ((M₂.det : ℤ) : ZMod N)) :
    intMatToGL (M₁ * M₂) (by rw [Matrix.det_mul, Int.cast_mul]; exact h₁.mul h₂) =
      intMatToGL M₁ h₁ * intMatToGL M₂ h₂ := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- First-column map sending `g ∈ SL(2, ℤ)` to `[g₀₀ : g₁₀] ∈ ProjLineZMod N`. -/
@[expose]
def sl2FirstColProj {N : ℕ} (g : SL(2, ℤ)) : ProjLineZMod N :=
  ProjLineZMod.mk ⟨((g 0 0 : ZMod N), (g 1 0 : ZMod N)), by
    refine ⟨(g 1 1 : ZMod N), -(g 0 1 : ZMod N), ?_⟩
    have hdet := congrArg (Int.cast : ℤ → ZMod N) g.det_coe
    rw [Matrix.det_fin_two] at hdet
    push_cast at hdet
    linear_combination hdet⟩

/-- Unfolding identity for `TauCeti.sl2FirstColProj`. -/
theorem sl2FirstColProj_def {N : ℕ} (g : SL(2, ℤ)) :
    sl2FirstColProj (N := N) g =
      ProjLineZMod.mk ⟨((g 0 0 : ZMod N), (g 1 0 : ZMod N)),
        ⟨(g 1 1 : ZMod N), -(g 0 1 : ZMod N), by
          have hdet := congrArg (Int.cast : ℤ → ZMod N) g.det_coe
          rw [Matrix.det_fin_two] at hdet; push_cast at hdet; linear_combination hdet⟩⟩ :=
  rfl

/-- Two matrices `g₁, g₂ ∈ SL(2, ℤ)` represent the same left coset in `SL(2, ℤ) ⧸ Gamma0 N` iff
their first columns agree in `ProjLineZMod N`. -/
theorem sl2FirstColProj_eq_iff {N : ℕ} (g₁ g₂ : SL(2, ℤ)) :
    sl2FirstColProj (N := N) g₁ = sl2FirstColProj g₂ ↔
      (g₁ : SL(2, ℤ) ⧸ Gamma0 N) = (g₂ : SL(2, ℤ) ⧸ Gamma0 N) := by
  rw [sl2FirstColProj, sl2FirstColProj, ProjLineZMod.mk_eq_mk_iff, QuotientGroup.eq, Gamma0_mem]
  have h10 : (((g₁⁻¹ * g₂ : SL(2, ℤ)) 1 0 : ℤ) : ZMod N) =
      -(g₁ 1 0 : ZMod N) * (g₂ 0 0 : ZMod N) + (g₁ 0 0 : ZMod N) * (g₂ 1 0 : ZMod N) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, SL2_inv_expl]
    simp
  rw [h10]
  constructor
  · rintro ⟨u, hu⟩
    have hx : (u : ZMod N) * (g₂ 0 0 : ZMod N) = (g₁ 0 0 : ZMod N) :=
      congrArg (fun p : AdmissiblePair N ↦ p.1.1) hu
    have hy : (u : ZMod N) * (g₂ 1 0 : ZMod N) = (g₁ 1 0 : ZMod N) :=
      congrArg (fun p : AdmissiblePair N ↦ p.1.2) hu
    rw [← hx, ← hy]; ring
  · intro hrel
    have hdet₁ := congrArg (Int.cast : ℤ → ZMod N) g₁.det_coe
    have hdet₂ := congrArg (Int.cast : ℤ → ZMod N) g₂.det_coe
    rw [Matrix.det_fin_two] at hdet₁ hdet₂
    push_cast at hdet₁ hdet₂
    let uval : ZMod N := (g₂ 1 1 : ZMod N) * (g₁ 0 0 : ZMod N) -
      (g₂ 0 1 : ZMod N) * (g₁ 1 0 : ZMod N)
    let vval : ZMod N := (g₁ 1 1 : ZMod N) * (g₂ 0 0 : ZMod N) -
      (g₁ 0 1 : ZMod N) * (g₂ 1 0 : ZMod N)
    have hx : uval * (g₂ 0 0 : ZMod N) = (g₁ 0 0 : ZMod N) := by
      dsimp [uval]
      linear_combination (g₁ 0 0 : ZMod N) * hdet₂ + (g₂ 0 1 : ZMod N) * hrel
    have hy : uval * (g₂ 1 0 : ZMod N) = (g₁ 1 0 : ZMod N) := by
      dsimp [uval]
      linear_combination (g₁ 1 0 : ZMod N) * hdet₂ + (g₂ 1 1 : ZMod N) * hrel
    have huv : uval * vval = 1 := by
      calc uval * vval
          = (g₁ 1 1 : ZMod N) * (uval * (g₂ 0 0 : ZMod N)) -
              (g₁ 0 1 : ZMod N) * (uval * (g₂ 1 0 : ZMod N)) := by dsimp [vval]; ring
        _ = (g₁ 1 1 : ZMod N) * (g₁ 0 0 : ZMod N) -
              (g₁ 0 1 : ZMod N) * (g₁ 1 0 : ZMod N) := by rw [hx, hy]
        _ = 1 := by linear_combination hdet₁
    exact ⟨⟨uval, vval, huv, by rw [mul_comm]; exact huv⟩, Subtype.ext (Prod.ext hx hy)⟩

/-- Canonical bijection `SL(2, ℤ) ⧸ Gamma0 N ≃ ProjLineZMod N` sending `g · Γ₀(N)` to the
projective first column `[g₀₀ : g₁₀]`. -/
@[expose]
noncomputable def gamma0CosetEquivProjLine (N : ℕ) :
    (SL(2, ℤ) ⧸ Gamma0 N) ≃ ProjLineZMod N := by
  refine Equiv.ofBijective
    (Quotient.lift (fun g : SL(2, ℤ) ↦ sl2FirstColProj (N := N) g) fun g₁ g₂ h ↦
      (sl2FirstColProj_eq_iff g₁ g₂).mpr (Quotient.sound h))
    ⟨?_, ?_⟩
  · intro q₁ q₂ h
    induction q₁ using QuotientGroup.induction_on with | H g₁ =>
    induction q₂ using QuotientGroup.induction_on with | H g₂ =>
    exact (sl2FirstColProj_eq_iff g₁ g₂).mp h
  · intro L
    induction L using Quotient.inductionOn' with | h v =>
    obtain ⟨a, b, hab⟩ := v.2
    let A : SpecialLinearGroup (Fin 2) (ZMod N) :=
      ⟨!![v.1.1, -b; v.1.2, a], by rw [Matrix.det_fin_two_of]; linear_combination hab⟩
    obtain ⟨g, hg⟩ := map_intCast_zmod_surjective A
    have h00 : (g 0 0 : ZMod N) = v.1.1 := by
      simpa [A] using congrArg (fun B : SpecialLinearGroup (Fin 2) (ZMod N) ↦ B.1 0 0) hg
    have h10 : (g 1 0 : ZMod N) = v.1.2 := by
      simpa [A] using congrArg (fun B : SpecialLinearGroup (Fin 2) (ZMod N) ↦ B.1 1 0) hg
    refine ⟨(g : SL(2, ℤ) ⧸ Gamma0 N), ?_⟩
    change sl2FirstColProj g = Quotient.mk'' v
    rw [sl2FirstColProj, ProjLineZMod.mk_def]
    exact congrArg Quotient.mk'' (Subtype.ext (Prod.ext h00 h10))

@[simp, nolint unusedArguments]
theorem gamma0CosetEquivProjLine_mk {N : ℕ} [NeZero N] (g : SL(2, ℤ)) :
    gamma0CosetEquivProjLine N (g : SL(2, ℤ) ⧸ Gamma0 N) = sl2FirstColProj g :=
  rfl

/-- Bottom-row map sending `g ∈ SL(2, ℤ)` to `[g₁₀ : g₁₁] ∈ ProjLineZMod N` (parametrizing right
cosets `Gamma0 N \ SL(2, ℤ)`). -/
@[expose]
def sl2BottomRowProj {N : ℕ} (g : SL(2, ℤ)) : ProjLineZMod N :=
  ProjLineZMod.mk ⟨((g 1 0 : ZMod N), (g 1 1 : ZMod N)), by
    refine ⟨-(g 0 1 : ZMod N), (g 0 0 : ZMod N), ?_⟩
    have hdet := congrArg (Int.cast : ℤ → ZMod N) g.det_coe
    rw [Matrix.det_fin_two] at hdet
    push_cast at hdet
    linear_combination hdet⟩

/-- Unfolding identity for `ModularForm.sl2BottomRowProj`. -/
theorem sl2BottomRowProj_def {N : ℕ} (g : SL(2, ℤ)) :
    sl2BottomRowProj (N := N) g =
      ProjLineZMod.mk ⟨((g 1 0 : ZMod N), (g 1 1 : ZMod N)),
        ⟨-(g 0 1 : ZMod N), (g 0 0 : ZMod N), by
          have hdet := congrArg (Int.cast : ℤ → ZMod N) g.det_coe
          rw [Matrix.det_fin_two] at hdet; push_cast at hdet; linear_combination hdet⟩⟩ :=
  rfl

/-- Two matrices `g₁, g₂ ∈ SL(2, ℤ)` have equal `sl2BottomRowProj` iff `g₁ * g₂⁻¹ ∈ Gamma0 N`. -/
theorem sl2BottomRowProj_eq_iff {N : ℕ} (g₁ g₂ : SL(2, ℤ)) :
    sl2BottomRowProj (N := N) g₁ = sl2BottomRowProj g₂ ↔ g₁ * g₂⁻¹ ∈ Gamma0 N := by
  rw [sl2BottomRowProj, sl2BottomRowProj, ProjLineZMod.mk_eq_mk_iff, Gamma0_mem]
  have h10 : (((g₁ * g₂⁻¹ : SL(2, ℤ)) 1 0 : ℤ) : ZMod N) =
      (g₁ 1 0 : ZMod N) * (g₂ 1 1 : ZMod N) - (g₁ 1 1 : ZMod N) * (g₂ 1 0 : ZMod N) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, SL2_inv_expl]
    simp; ring
  rw [h10]
  constructor
  · rintro ⟨u, hu⟩
    have hx : (u : ZMod N) * (g₂ 1 0 : ZMod N) = (g₁ 1 0 : ZMod N) :=
      congrArg (fun p : AdmissiblePair N ↦ p.1.1) hu
    have hy : (u : ZMod N) * (g₂ 1 1 : ZMod N) = (g₁ 1 1 : ZMod N) :=
      congrArg (fun p : AdmissiblePair N ↦ p.1.2) hu
    rw [← hx, ← hy]; ring
  · intro hrel
    have hdet₁ := congrArg (Int.cast : ℤ → ZMod N) g₁.det_coe
    have hdet₂ := congrArg (Int.cast : ℤ → ZMod N) g₂.det_coe
    rw [Matrix.det_fin_two] at hdet₁ hdet₂
    push_cast at hdet₁ hdet₂
    let uval : ZMod N := (g₂ 0 0 : ZMod N) * (g₁ 1 1 : ZMod N) -
      (g₂ 0 1 : ZMod N) * (g₁ 1 0 : ZMod N)
    let vval : ZMod N := (g₁ 0 0 : ZMod N) * (g₂ 1 1 : ZMod N) -
      (g₁ 0 1 : ZMod N) * (g₂ 1 0 : ZMod N)
    have hx : uval * (g₂ 1 0 : ZMod N) = (g₁ 1 0 : ZMod N) := by
      dsimp [uval]
      linear_combination (g₁ 1 0 : ZMod N) * hdet₂ - (g₂ 0 0 : ZMod N) * hrel
    have hy : uval * (g₂ 1 1 : ZMod N) = (g₁ 1 1 : ZMod N) := by
      dsimp [uval]
      linear_combination (g₁ 1 1 : ZMod N) * hdet₂ - (g₂ 0 1 : ZMod N) * hrel
    have huv : uval * vval = 1 := by
      calc uval * vval
          = (g₁ 0 0 : ZMod N) * (uval * (g₂ 1 1 : ZMod N)) -
              (g₁ 0 1 : ZMod N) * (uval * (g₂ 1 0 : ZMod N)) := by dsimp [vval]; ring
        _ = (g₁ 0 0 : ZMod N) * (g₁ 1 1 : ZMod N) -
              (g₁ 0 1 : ZMod N) * (g₁ 1 0 : ZMod N) := by rw [hx, hy]
        _ = 1 := hdet₁
    exact ⟨⟨uval, vval, huv, by rw [mul_comm]; exact huv⟩, Subtype.ext (Prod.ext hx hy)⟩

/-- Surjectivity of `sl2BottomRowProj` onto `ProjLineZMod N`. -/
theorem sl2BottomRowProj_surjective (N : ℕ) :
    Function.Surjective (sl2BottomRowProj (N := N)) := by
  intro L
  induction L using Quotient.inductionOn' with | h v =>
  obtain ⟨a, b, hab⟩ := v.2
  let A : SpecialLinearGroup (Fin 2) (ZMod N) :=
    ⟨!![b, -a; v.1.1, v.1.2], by rw [Matrix.det_fin_two_of]; linear_combination hab⟩
  obtain ⟨g, hg⟩ := map_intCast_zmod_surjective A
  have h10 : (g 1 0 : ZMod N) = v.1.1 := by
    simpa [A] using congrArg (fun B : SpecialLinearGroup (Fin 2) (ZMod N) ↦ B.1 1 0) hg
  have h11 : (g 1 1 : ZMod N) = v.1.2 := by
    simpa [A] using congrArg (fun B : SpecialLinearGroup (Fin 2) (ZMod N) ↦ B.1 1 1) hg
  exact ⟨g, congrArg Quotient.mk'' (Subtype.ext (Prod.ext h10 h11))⟩

/-- Predicate testing whether an integral binary quadratic form `f = ⟨a, b, c⟩` vanishes modulo `N`
at a point `L = [x : y] ∈ ProjLineZMod N`. -/
@[expose]
def ProjLineZMod.isQuadZero {N : ℕ} (f : BinaryQuadraticForm ℤ) (L : ProjLineZMod N) : Prop :=
  Quotient.liftOn' L
    (fun v ↦ (f.a : ZMod N) * v.1.1 ^ 2 + (f.b : ZMod N) * v.1.1 * v.1.2 +
      (f.c : ZMod N) * v.1.2 ^ 2 = 0)
    fun v w h ↦ propext <| by
      obtain ⟨u, rfl⟩ := orbitRel_apply.mp h
      have hfac :
          (f.a : ZMod N) * (u • w).1.1 ^ 2 +
            (f.b : ZMod N) * (u • w).1.1 * (u • w).1.2 +
            (f.c : ZMod N) * (u • w).1.2 ^ 2 =
          ((u : ZMod N) ^ 2) * ((f.a : ZMod N) * w.1.1 ^ 2 +
            (f.b : ZMod N) * w.1.1 * w.1.2 + (f.c : ZMod N) * w.1.2 ^ 2) := by
        simp only [smul_fst_admissiblePair, smul_snd_admissiblePair]
        ring
      rw [hfac]
      exact ⟨fun h0 ↦ (u.isUnit.pow 2).mul_right_eq_zero.mp h0, fun h0 ↦ by rw [h0, mul_zero]⟩

instance instDecidablePredIsQuadZero {N : ℕ} (f : BinaryQuadraticForm ℤ) :
    DecidablePred (ProjLineZMod.isQuadZero (N := N) f) := fun L ↦
  Quotient.recOnSubsingleton' L fun v ↦
    inferInstanceAs (Decidable ((f.a : ZMod N) * v.1.1 ^ 2 + (f.b : ZMod N) * v.1.1 * v.1.2 +
      (f.c : ZMod N) * v.1.2 ^ 2 = 0))

@[simp]
theorem ProjLineZMod.isQuadZero_mk {N : ℕ} (f : BinaryQuadraticForm ℤ) (v : AdmissiblePair N) :
    (ProjLineZMod.mk v).isQuadZero f ↔
      (f.a : ZMod N) * v.1.1 ^ 2 + (f.b : ZMod N) * v.1.1 * v.1.2 +
        (f.c : ZMod N) * v.1.2 ^ 2 = 0 :=
  Iff.rfl

/-- Number $\Phi_N(f)$ of projective zeros of `f` in `ProjLineZMod N`. -/
@[expose]
def projLineQuadZeros (N : ℕ) [NeZero N] (f : BinaryQuadraticForm ℤ) : ℕ :=
  (Finset.univ.filter (ProjLineZMod.isQuadZero (N := N) f)).card

/-- Unfolding identity for `TauCeti.projLineQuadZeros`. -/
theorem projLineQuadZeros_def (N : ℕ) [NeZero N] (f : BinaryQuadraticForm ℤ) :
    projLineQuadZeros N f = (Finset.univ.filter (ProjLineZMod.isQuadZero (N := N) f)).card :=
  rfl

/-- `projLineQuadZeros N` is invariant under `SL(2, ℤ)`-equivalence. -/
@[simp]
theorem projLineQuadZeros_smul {N : ℕ} [NeZero N] (g : SL(2, ℤ)) (f : BinaryQuadraticForm ℤ) :
    projLineQuadZeros N (g • f) = projLineQuadZeros N f := by
  rw [projLineQuadZeros_def, projLineQuadZeros_def]
  set A : Matrix (Fin 2) (Fin 2) ℤ := ((g : Matrix (Fin 2) (Fin 2) ℤ))ᵀ
  set B : Matrix (Fin 2) (Fin 2) ℤ := !![g 1 1, -(g 1 0); -(g 0 1), g 0 0]
  have hB_eq : B = (((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ))ᵀ := by
    rw [SL2_inv_expl]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hA : IsUnit ((A.det : ℤ) : ZMod N) := by
    rw [Matrix.det_transpose, g.det_coe]; simp
  have hB : IsUnit ((B.det : ℤ) : ZMod N) := by
    rw [hB_eq, Matrix.det_transpose, g⁻¹.det_coe]; simp
  have hAB : intMatToGL B hB * intMatToGL A hA = 1 := by
    rw [← intMatToGL_mul]
    have hmul : B * A = 1 := by
      rw [hB_eq, ← Matrix.transpose_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.transpose_one]
    ext i j; rw [Units.val_one, coe_intMatToGL, hmul]; fin_cases i <;> fin_cases j <;> simp
  have hBA : intMatToGL A hA * intMatToGL B hB = 1 := by
    rw [← intMatToGL_mul]
    have hmul : A * B = 1 := by
      rw [hB_eq, ← Matrix.transpose_mul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.transpose_one]
    ext i j; rw [Units.val_one, coe_intMatToGL, hmul]; fin_cases i <;> fin_cases j <;> simp
  let e : ProjLineZMod N ≃ ProjLineZMod N :=
    { toFun L := L.mulGL (intMatToGL B hB)
      invFun L := L.mulGL (intMatToGL A hA)
      left_inv L := by dsimp only; rw [← ProjLineZMod.mulGL_mul, hAB, ProjLineZMod.mulGL_one]
      right_inv L := by dsimp only; rw [← ProjLineZMod.mulGL_mul, hBA, ProjLineZMod.mulGL_one] }
  have hquad : ∀ v : AdmissiblePair N,
      (ProjLineZMod.mk v).isQuadZero (g • f) ↔
        (ProjLineZMod.mk (v.mulGL (intMatToGL B hB))).isQuadZero f := by
    intro v
    rw [ProjLineZMod.isQuadZero_mk, ProjLineZMod.isQuadZero_mk,
      BinaryQuadraticForm.smul_a, BinaryQuadraticForm.smul_b, BinaryQuadraticForm.smul_c]
    dsimp [AdmissiblePair.mulGL, B]
    simp only [coe_intMatToGL, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast
    exact ⟨fun h0 ↦ by linear_combination h0, fun h0 ↦ by linear_combination h0⟩
  refine Finset.card_nbij' e e.symm (fun L hL ↦ ?_) (fun L hL ↦ ?_)
    (fun L _ ↦ e.symm_apply_apply L) (fun L _ ↦ e.apply_symm_apply L)
  · rw [Finset.mem_coe, Finset.mem_filter] at hL ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    induction L using Quotient.inductionOn' with | h v =>
    rw [← ProjLineZMod.mk_def] at hL ⊢
    exact (hquad v).mp hL.2
  · rw [Finset.mem_coe, Finset.mem_filter] at hL ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    obtain ⟨v, hv⟩ : ∃ v, ProjLineZMod.mk v = e.symm L :=
      Quotient.inductionOn' (e.symm L) fun v ↦ ⟨v, rfl⟩
    rw [← hv, hquad v, ← ProjLineZMod.mulGL_mk]
    change (e (ProjLineZMod.mk v)).isQuadZero f
    rw [hv, e.apply_symm_apply L]
    exact hL.2

/-- `projLineQuadZeros N` is invariant under middle-coefficient reflection
`⟨a, b, c⟩ ↦ ⟨a, -b, c⟩`. -/
@[simp]
theorem projLineQuadZeros_reflected {N : ℕ} [NeZero N] (f : BinaryQuadraticForm ℤ) :
    projLineQuadZeros N f.reflected = projLineQuadZeros N f := by
  rw [projLineQuadZeros_def, projLineQuadZeros_def]
  have hd : IsUnit (((!![-1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ).det : ℤ) : ZMod N) := by
    rw [Matrix.det_fin_two_of]; norm_num
  set J := intMatToGL !![-1, 0; 0, 1] hd
  have hJJ : J * J = 1 := by
    dsimp [J]; rw [← intMatToGL_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp
  let e : ProjLineZMod N → ProjLineZMod N := fun L ↦ L.mulGL J
  have he_inv : ∀ L, e (e L) = L := fun L ↦ by
    dsimp [e]; rw [← ProjLineZMod.mulGL_mul, hJJ, ProjLineZMod.mulGL_one]
  have hquad : ∀ v : AdmissiblePair N,
      (ProjLineZMod.mk v).isQuadZero f.reflected ↔
        (ProjLineZMod.mk (v.mulGL J)).isQuadZero f := by
    intro v
    rw [ProjLineZMod.isQuadZero_mk, ProjLineZMod.isQuadZero_mk,
      BinaryQuadraticForm.reflected_a, BinaryQuadraticForm.reflected_b,
      BinaryQuadraticForm.reflected_c]
    dsimp [AdmissiblePair.mulGL, J]
    simp only [coe_intMatToGL, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    push_cast
    exact ⟨fun h0 ↦ by linear_combination h0, fun h0 ↦ by linear_combination h0⟩
  refine Finset.card_nbij' e e (fun L hL ↦ ?_) (fun L hL ↦ ?_) (fun L _ ↦ he_inv L)
    (fun L _ ↦ he_inv L)
  · rw [Finset.mem_coe, Finset.mem_filter] at hL ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    induction L using Quotient.inductionOn' with | h v =>
    exact (hquad v).mp hL.2
  · rw [Finset.mem_coe, Finset.mem_filter] at hL ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    induction L using Quotient.inductionOn' with | h v =>
    rw [← ProjLineZMod.mk_def] at hL ⊢
    change (ProjLineZMod.mk (v.mulGL J)).isQuadZero f.reflected
    rw [hquad, ← ProjLineZMod.mulGL_mk]
    change (e (e (ProjLineZMod.mk v))).isQuadZero f
    rw [he_inv]; exact hL.2

/-- Adjugate determinant lemma on `2 × 2` integer matrices. -/
theorem det_adjugate_fin_two_int (M : Matrix (Fin 2) (Fin 2) ℤ) : M.adjugate.det = M.det := by
  rw [Matrix.adjugate_fin_two, Matrix.det_fin_two_of, Matrix.det_fin_two]; ring

/-- For any integral matrix `M` whose determinant is a unit in `ZMod N`, the number of fixed points
of `L ↦ L · adj(M)` on `ProjLineZMod N` equals `projLineQuadZeros N (ofMatrix M)`. -/
theorem card_fixed_mulGL_adjugate_eq_projLineQuadZeros {N : ℕ} [NeZero N]
    (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : IsUnit ((M.det : ℤ) : ZMod N)) :
    (Finset.univ.filter (fun L : ProjLineZMod N ↦
      L.mulGL (intMatToGL M.adjugate (by rwa [det_adjugate_fin_two_int])) = L)).card =
    projLineQuadZeros N (BinaryQuadraticForm.ofMatrix M) := by
  rw [projLineQuadZeros_def]
  have hS : IsUnit (((S : Matrix (Fin 2) (Fin 2) ℤ).det : ℤ) : ZMod N) := by
    rw [Matrix.SpecialLinearGroup.det_coe]; simp
  set gS := intMatToGL (S : Matrix (Fin 2) (Fin 2) ℤ) hS
  have hSS : gS * gS = -1 := by
    dsimp only [gS]; rw [← intMatToGL_mul]; ext i j; fin_cases i <;> fin_cases j <;> simp [coe_S]
  let e : ProjLineZMod N → ProjLineZMod N := fun L ↦ L.mulGL gS
  have he_inv : ∀ L, e (e L) = L := fun L ↦ by
    dsimp [e]; rw [← ProjLineZMod.mulGL_mul, hSS, ProjLineZMod.mulGL_neg, ProjLineZMod.mulGL_one]
  set gAdj := intMatToGL M.adjugate (by rwa [det_adjugate_fin_two_int])
  have hiff : ∀ L : ProjLineZMod N,
      L.mulGL gAdj = L ↔ (e L).isQuadZero (BinaryQuadraticForm.ofMatrix M) := by
    intro L
    induction L using Quotient.inductionOn' with | h v =>
    rw [← ProjLineZMod.mk_def]
    change ProjLineZMod.mk (v.mulGL gAdj) = ProjLineZMod.mk v ↔
      (ProjLineZMod.mk (v.mulGL gS)).isQuadZero (BinaryQuadraticForm.ofMatrix M)
    rw [ProjLineZMod.mk_eq_mk_iff, ProjLineZMod.isQuadZero_mk, BinaryQuadraticForm.ofMatrix_a,
      BinaryQuadraticForm.ofMatrix_b, BinaryQuadraticForm.ofMatrix_c]
    set x := v.1.1
    set y := v.1.2
    set a := (M 0 0 : ZMod N)
    set b := (M 0 1 : ZMod N)
    set c := (M 1 0 : ZMod N)
    set d := (M 1 1 : ZMod N)
    have hw1 : (v.mulGL gAdj).1.1 = x * d - y * c := by
      simp [AdmissiblePair.mulGL, gAdj, Matrix.adjugate_fin_two, x, y, c, d]; ring
    have hw2 : (v.mulGL gAdj).1.2 = -x * b + y * a := by
      simp [AdmissiblePair.mulGL, gAdj, Matrix.adjugate_fin_two, x, y, a, b]
    have hs1 : (v.mulGL gS).1.1 = y := by simp [AdmissiblePair.mulGL, gS, coe_S, y]
    have hs2 : (v.mulGL gS).1.2 = -x := by simp [AdmissiblePair.mulGL, gS, coe_S, x]
    rw [hs1, hs2]
    push_cast
    change (∃ u : (ZMod N)ˣ, u • v = v.mulGL gAdj) ↔
      c * y ^ 2 + (d - a) * y * -x + -b * (-x) ^ 2 = 0
    constructor
    · rintro ⟨u, hu⟩
      have hx : (u : ZMod N) * x = x * d - y * c :=
        (congrArg (fun p : AdmissiblePair N ↦ p.1.1) hu).trans hw1
      have hy : (u : ZMod N) * y = -x * b + y * a :=
        (congrArg (fun p : AdmissiblePair N ↦ p.1.2) hu).trans hw2
      linear_combination y * hx - x * hy
    · intro hq
      obtain ⟨α, β, hαβ⟩ := v.2
      obtain ⟨α', β', hα'β'⟩ := (v.mulGL gAdj).2
      let uval : ZMod N := α * (v.mulGL gAdj).1.1 + β * (v.mulGL gAdj).1.2
      have hux : uval * x = (v.mulGL gAdj).1.1 := by
        dsimp [uval]; rw [hw1, hw2]
        linear_combination (x * d - y * c) * hαβ + β * hq
      have huy : uval * y = (v.mulGL gAdj).1.2 := by
        dsimp [uval]; rw [hw1, hw2]
        linear_combination (-x * b + y * a) * hαβ - α * hq
      have hu_unit : IsUnit uval := by
        refine IsUnit.of_mul_eq_one (α' * x + β' * y) ?_
        linear_combination α' * hux + β' * huy + hα'β'
      refine ⟨hu_unit.unit, Subtype.ext (Prod.ext ?_ ?_)⟩
      · simpa [x] using hux
      · simpa [y] using huy
  refine Finset.card_nbij' e e (fun L hL ↦ ?_) (fun L hL ↦ ?_) (fun L _ ↦ he_inv L)
    (fun L _ ↦ he_inv L)
  · rw [Finset.mem_coe, Finset.mem_filter] at hL ⊢
    exact ⟨Finset.mem_univ _, (hiff L).mp hL.2⟩
  · rw [Finset.mem_coe, Finset.mem_filter] at hL ⊢
    have hLe : e (e L) = L := he_inv L
    exact ⟨Finset.mem_univ _, (hiff (e L)).mpr (by rw [hLe]; exact hL.2)⟩

end ModularForm
