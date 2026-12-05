module

public import PaperLib.NumberTheory.Diophantine.BinaryForm.Cubic
public import PaperLib.NumberTheory.Diophantine.BinaryForm.Quartic
public import Mathlib.Data.Set.Card

/-!
# Projective Thue Unit Solutions, `GL (Fin 2) ℤ` Equivariance, and Fiber Counting

This module develops the projective integer-pair quotient $\mathbb{Z}^2 / \{\pm 1\}$, unit Thue
solution sets $F(u, v) = \pm 1$ for integral binary cubic and quartic forms, explicit
`GL (Fin 2) ℤ`-equivariance bijections, coprimality and unimodular normalization of unit
solutions, canonical (under standard Lean axioms) classical Thue bound hypotheses
(Bennett--Okazaki, Delone--Nagell, and Akhtari), and the multiplicative fiber-counting bound used
in reductions of higher-variable index form equations.

## Main definitions

- `PaperLib.ProjectiveIntPairSetoid`, `PaperLib.ProjectiveIntPair`,
  `PaperLib.ProjectiveIntPair.mk`, `PaperLib.ProjectiveIntPair.smulGL`,
  `PaperLib.ProjectiveIntPair.smulGLRestrictEquiv`
- `PaperLib.BinaryCubicForm.thueUnitSolutions`, `projectiveThueUnitSolutions`,
  `HasAtMostProjectiveThueSolutions`, `projectiveThueUnitSolutionsEquivOfGL`
- `PaperLib.BinaryQuarticForm.thueUnitSolutions`, `projectiveThueUnitSolutions`,
  `HasAtMostProjectiveThueSolutions`, `projectiveThueUnitSolutionsEquivOfGL`
- `PaperLib.BinaryCubicForm.SatisfiesBennettOkazakiBound`,
  `SatisfiesBennettOkazakiLargeDiscBound`, `SatisfiesDeloneNagellBound`,
  `PaperLib.BinaryQuarticForm.SatisfiesQuarticThueLargeDiscBound`,
  `SatisfiesAkhtariNegDiscBound`

## Main results

- `PaperLib.ProjectiveIntPair.mk_eq_iff`, `PaperLib.ProjectiveIntPair.mk_neg`,
  `PaperLib.ProjectiveIntPair.smulGL_mk`, `PaperLib.ProjectiveIntPair.smulGL_inv_mk`
- `PaperLib.BinaryCubicForm.eval_actMatrix_inv_gl`,
  `IsGL2ZEquiv.projectiveThueUnitSolutions_equiv`,
  `IsGL2ZEquiv.hasAtMostProjectiveThueSolutions_iff`, `gcd_eq_one_of_mem_thueUnitSolutions`,
  `exists_gl_actMatrix_a_eq_eval_of_mem_thueUnitSolutions`
- `PaperLib.BinaryQuarticForm.eval_actMatrix_inv_gl`,
  `IsGL2ZEquiv.projectiveThueUnitSolutions_equiv`,
  `IsGL2ZEquiv.hasAtMostProjectiveThueSolutions_iff`, `gcd_eq_one_of_mem_thueUnitSolutions`,
  `exists_gl_actMatrix_a_eq_eval_of_mem_thueUnitSolutions`
- `PaperLib.finite_and_natCard_le_mul_of_fiber_bound`,
  `PaperLib.finite_and_ncard_le_mul_of_fiber_bound`

## References

- E. Bombieri & W. M. Schmidt (1987), *On Thue's equation*, Inventiones Mathematicae
  (doi:10.1007/bf01405092).
- C. L. Stewart (1991), *On the Number of Solutions of Polynomial Congruences and Thue Equations*,
  Journal of the American Mathematical Society (doi:10.1090/s0894-0347-1991-1119199-x).
- M. A. Bennett (2001), *On the representation of unity by binary cubic forms*, Transactions of
  the American Mathematical Society (doi:10.1090/s0002-9947-00-02658-1).
- T. N. Shorey & R. Tijdeman (1986), *Exponential Diophantine Equations*, Cambridge University
  Press (doi:10.1017/cbo9780511566042).
- N. P. Smart (1998), *The Algorithmic Resolution of Diophantine Equations*, Cambridge University
  Press (doi:10.1017/cbo9781107359994).
- J.-H. Evertse & K. Győry (2015), *Unit Equations in Diophantine Number Theory*, Cambridge
  University Press (doi:10.1017/cbo9781316160749).
-/

public section

open Matrix

namespace PaperLib

/-! ### Part 1: Projective integer pairs -/

private lemma gl2z_det_sq (A : GL (Fin 2) ℤ) : A.1.det ^ 2 = 1 := by
  rcases Int.units_eq_one_or (Matrix.GeneralLinearGroup.det A) with h | h <;>
    have h1 := congrArg Units.val h <;>
    [rw [show A.1.det = 1 from h1]; rw [show A.1.det = -1 from h1]] <;> norm_num

private lemma gl2z_inv_eq_adjugate (A : GL (Fin 2) ℤ) :
    (A⁻¹ : GL (Fin 2) ℤ).1 = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then if j = 0 then A.1.det * A.1 1 1 else -(A.1.det * A.1 0 1)
      else if j = 0 then -(A.1.det * A.1 1 0) else A.1.det * A.1 0 0 := by
  set B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then if j = 0 then A.1.det * A.1 1 1 else -(A.1.det * A.1 0 1)
    else if j = 0 then -(A.1.det * A.1 1 0) else A.1.det * A.1 0 0
  have hAB : A.1 * B = 1 := by
    have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = A.1.det := (Matrix.det_fin_two A.1).symm
    have hsq : A.1.det * A.1.det = 1 := by rw [← pow_two, gl2z_det_sq A]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [B, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero, zero_ne_one]
    · calc _ = A.1.det * (A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0) := by ring
        _ = 1 := by rw [hdet, hsq]
    · ring
    · ring
    · calc _ = A.1.det * (A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0) := by ring
        _ = 1 := by rw [hdet, hsq]
  have hinvA : (A⁻¹ : GL (Fin 2) ℤ).1 * A.1 = 1 := by
    simpa only [Units.val_mul, Units.val_one] using congrArg Units.val (inv_mul_cancel A)
  calc (A⁻¹ : GL (Fin 2) ℤ).1 = ((A⁻¹ : GL (Fin 2) ℤ).1 * A.1) * B := by
        rw [Matrix.mul_assoc, hAB, mul_one]
    _ = B := by rw [hinvA, one_mul]

private def bezoutGL {u v : ℤ} (h : Int.gcd u v = 1) : GL (Fin 2) ℤ := by
  let s : ℤ := Int.gcdA u v; let t : ℤ := Int.gcdB u v
  have hst : u * s + v * t = 1 := by
    have hg := Int.gcd_eq_gcd_ab u v; rw [h, Nat.cast_one] at hg; linarith
  let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then if j = 0 then u else -t else if j = 0 then v else s
  let Ainv : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 then if j = 0 then s else t else if j = 0 then -v else u
  refine ⟨A, Ainv, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp only [A, Ainv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero, zero_ne_one] <;> linarith)

private lemma bezoutGL_col0 {u v : ℤ} (h : Int.gcd u v = 1) :
    (bezoutGL h).1 0 0 = u ∧ (bezoutGL h).1 1 0 = v := by simp [bezoutGL]

private lemma gcd_eq_one_of_homog_unit {u v : ℤ} {k : ℕ} {val : ℤ} (hk : 1 ≤ k)
    (heval : val = 1 ∨ val = -1)
    (hscale : ∀ g u₁ v₁ : ℤ, u = g * u₁ → v = g * v₁ → ∃ w, val = g ^ k * w) :
    Int.gcd u v = 1 := by
  obtain ⟨u₁, hu⟩ := Int.gcd_dvd_left u v; obtain ⟨v₁, hv⟩ := Int.gcd_dvd_right u v
  set g : ℤ := ((Int.gcd u v : ℕ) : ℤ); obtain ⟨w, hw⟩ := hscale g u₁ v₁ hu hv
  have hgk : g ∣ g ^ k := dvd_pow_self g (by omega)
  have hdvd : g ∣ 1 := by
    rcases heval with h1 | h1
    · rw [← h1, hw]; exact dvd_mul_of_dvd_left hgk w
    · rw [← show -(g ^ k * w) = 1 by linarith]; exact dvd_neg.mpr (dvd_mul_of_dvd_left hgk w)
  exact Nat.dvd_one.mp (Int.ofNat_dvd.mp hdvd)

private lemma finite_and_ncard_iff_of_equiv {α β : Type*} {s : Set α} {t : Set β}
    (e : s ≃ t) (N : ℕ) : (s.Finite ∧ s.ncard ≤ N) ↔ (t.Finite ∧ t.ncard ≤ N) := by
  have hfin : s.Finite ↔ t.Finite := by
    rw [← Set.finite_coe_iff, ← Set.finite_coe_iff]
    exact ⟨fun hs ↦ Finite.of_equiv _ e, fun ht ↦ Finite.of_equiv _ e.symm⟩
  have hcard : s.ncard = t.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact Nat.card_congr e
  rw [hfin, hcard]

/-- The antipodal equivalence relation on `ℤ × ℤ`, identifying `(u, v)` with `(-u, -v)`. -/
def ProjectiveIntPairSetoid : Setoid (ℤ × ℤ) where
  r p q := p = q ∨ p = (-q.1, -q.2)
  iseqv :=
    ⟨fun _ ↦ Or.inl rfl,
     by rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ (h | h)
        · exact Or.inl h.symm
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact Or.inr (by simp),
     by rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ ⟨u₃, v₃⟩ (h₁ | h₁) (h₂ | h₂)
        · exact Or.inl (h₁.trans h₂)
        · exact Or.inr (h₁.trans h₂)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂; exact Or.inr h₁
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₁; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
          exact Or.inl (by simp)⟩

theorem projectiveIntPairSetoid_r (p q : ℤ × ℤ) :
    ProjectiveIntPairSetoid.r p q ↔ p = q ∨ p = (-q.1, -q.2) := by exact Iff.rfl

/-- Projective integer pairs $\mathbb{P}(\mathbb{Z}^2) = \mathbb{Z}^2 / \{\pm 1\}$, identifying
each pair `(u, v)` with its antipode `(-u, -v)`. -/
@[expose]
def ProjectiveIntPair : Type := Quotient ProjectiveIntPairSetoid

namespace ProjectiveIntPair

/-- The canonical quotient map sending `(u, v) : ℤ × ℤ` to its antipodal class `[u : v]`. -/
def mk (u v : ℤ) : ProjectiveIntPair := Quotient.mk ProjectiveIntPairSetoid (u, v)

theorem mk_def (u v : ℤ) : mk u v = Quotient.mk ProjectiveIntPairSetoid (u, v) := by rfl

/-- Induction principle for `ProjectiveIntPair` via coordinate representatives `(u, v)`. -/
@[elab_as_elim] theorem ind {motive : ProjectiveIntPair → Prop}
    (h : ∀ u v : ℤ, motive (mk u v)) (q : ProjectiveIntPair) : motive q :=
  Quotient.ind (fun p ↦ h p.1 p.2) q

/-- Every projective integer pair is represented by some `(u, v) : ℤ × ℤ`. -/
theorem exists_mk (q : ProjectiveIntPair) : ∃ u v : ℤ, mk u v = q :=
  ind (fun u v ↦ ⟨u, v, rfl⟩) q

@[simp, grind =] theorem mk_eq_iff (u₁ v₁ u₂ v₂ : ℤ) :
    mk u₁ v₁ = mk u₂ v₂ ↔
      (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = -u₂ ∧ v₁ = -v₂) := by
  change Quotient.mk ProjectiveIntPairSetoid (u₁, v₁) =
      Quotient.mk ProjectiveIntPairSetoid (u₂, v₂) ↔ _
  rw [Quotient.eq (r := ProjectiveIntPairSetoid), projectiveIntPairSetoid_r,
    Prod.mk.injEq, Prod.mk.injEq]

@[simp, grind =] theorem mk_neg (u v : ℤ) : mk (-u) (-v) = mk u v := by
  rw [mk_eq_iff]; exact Or.inr ⟨rfl, rfl⟩

/-- Scaling both coordinates by a unit `ε ∈ {-1, 1}` preserves a projective integer pair. -/
theorem mk_smul_unit {ε : ℤ} (hε : ε ^ 2 = 1) (u v : ℤ) : mk (ε * u) (ε * v) = mk u v := by
  rcases sq_eq_one_iff.mp hε with rfl | rfl <;> simp

/-- Underlying left action map of `GL (Fin 2) ℤ` on `ProjectiveIntPair`. -/
def smulGLFun (A : GL (Fin 2) ℤ) : ProjectiveIntPair → ProjectiveIntPair :=
  Quotient.lift
    (fun p : ℤ × ℤ ↦ mk (A.1 0 0 * p.1 + A.1 0 1 * p.2) (A.1 1 0 * p.1 + A.1 1 1 * p.2))
    (by rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ (h | h)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; rfl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          rw [mk_eq_iff]; exact Or.inr ⟨by ring, by ring⟩)

private lemma smulGLFun_one (q : ProjectiveIntPair) : smulGLFun 1 q = q := by
  refine ind (fun u v ↦ ?_) q
  change mk ((1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * u + (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * v)
    ((1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * u + (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * v) = mk u v
  simp

private lemma smulGLFun_mul (A B : GL (Fin 2) ℤ) (q : ProjectiveIntPair) :
    smulGLFun (A * B) q = smulGLFun A (smulGLFun B q) := by
  refine ind (fun u v ↦ ?_) q
  change mk ((A * B).1 0 0 * u + (A * B).1 0 1 * v) ((A * B).1 1 0 * u + (A * B).1 1 1 * v) =
    mk (A.1 0 0 * (B.1 0 0 * u + B.1 0 1 * v) + A.1 0 1 * (B.1 1 0 * u + B.1 1 1 * v))
      (A.1 1 0 * (B.1 0 0 * u + B.1 0 1 * v) + A.1 1 1 * (B.1 1 0 * u + B.1 1 1 * v))
  rw [mk_eq_iff]; left
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]; constructor <;> ring

/-- The left action of `A : GL (Fin 2) ℤ` on `ProjectiveIntPair` as an explicit equivalence
sending `[u : v]` to `[A₀₀ u + A₀₁ v : A₁₀ u + A₁₁ v]`. -/
def smulGL (A : GL (Fin 2) ℤ) : ProjectiveIntPair ≃ ProjectiveIntPair where
  toFun := smulGLFun A
  invFun := smulGLFun A⁻¹
  left_inv q := by rw [← smulGLFun_mul, inv_mul_cancel, smulGLFun_one]
  right_inv q := by rw [← smulGLFun_mul, mul_inv_cancel, smulGLFun_one]

@[simp, grind =] theorem smulGL_mk (A : GL (Fin 2) ℤ) (u v : ℤ) :
    smulGL A (mk u v) = mk (A.1 0 0 * u + A.1 0 1 * v) (A.1 1 0 * u + A.1 1 1 * v) := by rfl

@[simp] theorem smulGL_symm (A : GL (Fin 2) ℤ) : (smulGL A).symm = smulGL A⁻¹ := by rfl

@[simp] theorem smulGL_one_apply (q : ProjectiveIntPair) : smulGL 1 q = q := smulGLFun_one q

/-- `smulGL` is a left group action of `GL (Fin 2) ℤ` on `ProjectiveIntPair`. -/
theorem smulGL_mul_apply (A B : GL (Fin 2) ℤ) (q : ProjectiveIntPair) :
    smulGL (A * B) q = smulGL A (smulGL B q) := smulGLFun_mul A B q

/-- Explicit adjugate formula for `smulGL A⁻¹` on `mk u v`, independent of `det A`. -/
theorem smulGL_inv_mk (A : GL (Fin 2) ℤ) (u v : ℤ) :
    smulGL A⁻¹ (mk u v) = mk (A.1 1 1 * u - A.1 0 1 * v) (-A.1 1 0 * u + A.1 0 0 * v) := by
  rw [smulGL_mk, gl2z_inv_eq_adjugate]
  have h1 : A.1.det * A.1 1 1 * u + -(A.1.det * A.1 0 1) * v =
      A.1.det * (A.1 1 1 * u - A.1 0 1 * v) := by ring
  have h2 : -(A.1.det * A.1 1 0) * u + A.1.det * A.1 0 0 * v =
      A.1.det * (-A.1 1 0 * u + A.1 0 0 * v) := by ring
  simp only [Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
  rw [h1, h2, mk_smul_unit (gl2z_det_sq A)]

/-- Restrict `smulGL A⁻¹` to an equivalence between subsets `S, T : Set ProjectiveIntPair`
preserved under the adjugate and forward matrix actions. -/
def smulGLRestrictEquiv {S T : Set ProjectiveIntPair} (A : GL (Fin 2) ℤ)
    (hfwd : ∀ u v : ℤ, mk u v ∈ S →
      mk (A.1 1 1 * u - A.1 0 1 * v) (-A.1 1 0 * u + A.1 0 0 * v) ∈ T)
    (hbwd : ∀ u v : ℤ, mk u v ∈ T →
      mk (A.1 0 0 * u + A.1 0 1 * v) (A.1 1 0 * u + A.1 1 1 * v) ∈ S) : S ≃ T where
  toFun q := ⟨smulGL A⁻¹ q.1, by
    rcases q with ⟨q, hq⟩; obtain ⟨u, v, rfl⟩ := exists_mk q
    rw [smulGL_inv_mk]; exact hfwd u v hq⟩
  invFun q := ⟨smulGL A q.1, by
    rcases q with ⟨q, hq⟩; obtain ⟨u, v, rfl⟩ := exists_mk q
    rw [smulGL_mk]; exact hbwd u v hq⟩
  left_inv q := by ext; exact (smulGL A).apply_symm_apply q.1
  right_inv q := by ext; exact (smulGL A).symm_apply_apply q.1

end ProjectiveIntPair

private lemma mem_projective_mk_iff_of_neg {S : Set (ℤ × ℤ)}
    (hneg : ∀ u v : ℤ, (-u, -v) ∈ S ↔ (u, v) ∈ S) (u v : ℤ) :
    ProjectiveIntPair.mk u v ∈ {q | ∃ p ∈ S, ProjectiveIntPair.mk p.1 p.2 = q} ↔
      (u, v) ∈ S := by
  constructor
  · rintro ⟨⟨u', v'⟩, hp, hq⟩; rw [ProjectiveIntPair.mk_eq_iff] at hq
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hp
    · exact (hneg u v).mp hp
  · exact fun h ↦ ⟨(u, v), h, rfl⟩

/-! ### Part 2: Thue unit solutions and `GL (Fin 2) ℤ`-equivariance for binary cubic forms -/

namespace BinaryCubicForm

/-- The set of affine integer solutions `(u, v) ∈ ℤ × ℤ` to `F(u, v) = ±1`. -/
def thueUnitSolutions (F : BinaryCubicForm ℤ) : Set (ℤ × ℤ) :=
  {p | F.eval p.1 p.2 = 1 ∨ F.eval p.1 p.2 = -1}

theorem thueUnitSolutions_def (F : BinaryCubicForm ℤ) :
    F.thueUnitSolutions = {p | F.eval p.1 p.2 = 1 ∨ F.eval p.1 p.2 = -1} := by rfl

@[simp, grind =] theorem mem_thueUnitSolutions (F : BinaryCubicForm ℤ) (p : ℤ × ℤ) :
    p ∈ F.thueUnitSolutions ↔ F.eval p.1 p.2 = 1 ∨ F.eval p.1 p.2 = -1 := by exact Iff.rfl

theorem neg_mem_thueUnitSolutions (F : BinaryCubicForm ℤ) (u v : ℤ) :
    (-u, -v) ∈ F.thueUnitSolutions ↔ (u, v) ∈ F.thueUnitSolutions := by
  simp only [mem_thueUnitSolutions, eval_neg]; omega

@[simp] theorem thueUnitSolutions_neg_form (F : BinaryCubicForm ℤ) :
    (-F).thueUnitSolutions = F.thueUnitSolutions := by
  ext ⟨u, v⟩; simp only [mem_thueUnitSolutions, eval_neg_form]; omega

/-- Scaling `F` by a unit `ε ∈ {-1, 1}` preserves `F.thueUnitSolutions`. -/
theorem thueUnitSolutions_smul_unit {ε : ℤ} (hε : ε ^ 2 = 1) (F : BinaryCubicForm ℤ) :
    (ε • F).thueUnitSolutions = F.thueUnitSolutions := by
  rcases sq_eq_one_iff.mp hε with rfl | rfl
  · simp
  · rw [neg_one_smul, thueUnitSolutions_neg_form]

/-- Every integer solution `(u, v)` to `F(u, v) = ±1` is coprime. -/
theorem gcd_eq_one_of_mem_thueUnitSolutions {F : BinaryCubicForm ℤ} {u v : ℤ}
    (h : (u, v) ∈ F.thueUnitSolutions) : Int.gcd u v = 1 :=
  gcd_eq_one_of_homog_unit (k := 3) (by decide) ((mem_thueUnitSolutions F (u, v)).mp h)
    fun g u₁ v₁ hu hv ↦ ⟨F.eval u₁ v₁, by rw [hu, hv, F.eval_smul_args]⟩

/-- Any unit solution `(u, v)` extends to `A : GL (Fin 2) ℤ` with
`(F.actMatrix A.1).a = F.eval u v`. -/
theorem exists_gl_actMatrix_a_eq_eval_of_mem_thueUnitSolutions {F : BinaryCubicForm ℤ} {u v : ℤ}
    (h : (u, v) ∈ F.thueUnitSolutions) :
    ∃ A : GL (Fin 2) ℤ, (F.actMatrix A.1).a = F.eval u v := by
  have hg := gcd_eq_one_of_mem_thueUnitSolutions h; refine ⟨bezoutGL hg, ?_⟩
  rw [← eval_one_zero, eval_actMatrix, mul_one, mul_zero, add_zero, mul_one, mul_zero, add_zero,
    (bezoutGL_col0 hg).1, (bezoutGL_col0 hg).2]

/-- The set of projective integer pairs `[u : v]` representing solutions to `F(u, v) = ±1`. -/
def projectiveThueUnitSolutions (F : BinaryCubicForm ℤ) : Set ProjectiveIntPair :=
  {q | ∃ p ∈ F.thueUnitSolutions, ProjectiveIntPair.mk p.1 p.2 = q}

theorem projectiveThueUnitSolutions_def (F : BinaryCubicForm ℤ) :
    F.projectiveThueUnitSolutions =
      {q | ∃ p ∈ F.thueUnitSolutions, ProjectiveIntPair.mk p.1 p.2 = q} := by rfl

@[simp, grind =] theorem mem_projectiveThueUnitSolutions_mk (F : BinaryCubicForm ℤ) (u v : ℤ) :
    ProjectiveIntPair.mk u v ∈ F.projectiveThueUnitSolutions ↔
      F.eval u v = 1 ∨ F.eval u v = -1 :=
  mem_projective_mk_iff_of_neg (neg_mem_thueUnitSolutions F) u v

@[simp] theorem projectiveThueUnitSolutions_neg_form (F : BinaryCubicForm ℤ) :
    (-F).projectiveThueUnitSolutions = F.projectiveThueUnitSolutions := by
  simp only [projectiveThueUnitSolutions_def, thueUnitSolutions_neg_form]

/-- Scaling `F` by a unit `ε ∈ {-1, 1}` preserves `F.projectiveThueUnitSolutions`. -/
theorem projectiveThueUnitSolutions_smul_unit {ε : ℤ} (hε : ε ^ 2 = 1)
    (F : BinaryCubicForm ℤ) :
    (ε • F).projectiveThueUnitSolutions = F.projectiveThueUnitSolutions := by
  simp only [projectiveThueUnitSolutions_def, thueUnitSolutions_smul_unit hε]

/-- `F` has at most `N` projective Thue unit solutions (`Finite` and `ncard ≤ N`). -/
def HasAtMostProjectiveThueSolutions (F : BinaryCubicForm ℤ) (N : ℕ) : Prop :=
  F.projectiveThueUnitSolutions.Finite ∧ F.projectiveThueUnitSolutions.ncard ≤ N

theorem hasAtMostProjectiveThueSolutions_def (F : BinaryCubicForm ℤ) (N : ℕ) :
    F.HasAtMostProjectiveThueSolutions N ↔
      F.projectiveThueUnitSolutions.Finite ∧ F.projectiveThueUnitSolutions.ncard ≤ N := by
  exact Iff.rfl

/-- Monotonicity of `HasAtMostProjectiveThueSolutions` in the upper bound `N`. -/
theorem HasAtMostProjectiveThueSolutions.mono {F : BinaryCubicForm ℤ} {M N : ℕ}
    (h : F.HasAtMostProjectiveThueSolutions M) (hMN : M ≤ N) :
    F.HasAtMostProjectiveThueSolutions N := ⟨h.1, h.2.trans hMN⟩

/-- Adjugate evaluation for `A : GL (Fin 2) ℤ`: evaluating `F.actMatrix A.1` at
`(A₁₁ u - A₀₁ v, -A₁₀ u + A₀₀ v)` yields `A.1.det ^ 3 * F.eval u v`. -/
theorem eval_actMatrix_inv_gl (A : GL (Fin 2) ℤ) (F : BinaryCubicForm ℤ) (u v : ℤ) :
    (F.actMatrix A.1).eval (A.1 1 1 * u - A.1 0 1 * v) (-A.1 1 0 * u + A.1 0 0 * v) =
      A.1.det ^ 3 * F.eval u v := F.eval_actMatrix_adjugate A.1 u v

/-- Explicit bijection between the projective Thue unit solutions of `F` and `F.actMatrix A.1`
for `A : GL (Fin 2) ℤ`, induced by `ProjectiveIntPair.smulGL A⁻¹`. -/
def projectiveThueUnitSolutionsEquivOfGL (A : GL (Fin 2) ℤ) (F : BinaryCubicForm ℤ) :
    F.projectiveThueUnitSolutions ≃ (F.actMatrix A.1).projectiveThueUnitSolutions :=
  ProjectiveIntPair.smulGLRestrictEquiv A
    (fun u v hq ↦ by
      rw [mem_projectiveThueUnitSolutions_mk, eval_actMatrix_inv_gl]
      rw [mem_projectiveThueUnitSolutions_mk] at hq
      rcases sq_eq_one_iff.mp (gl2z_det_sq A) with hdet | hdet <;>
        rw [hdet] <;> rcases hq with h1 | h1 <;> rw [h1] <;> norm_num)
    (fun u v hq ↦ by
      rw [mem_projectiveThueUnitSolutions_mk]
      rwa [mem_projectiveThueUnitSolutions_mk, eval_actMatrix] at hq)

@[simp] theorem projectiveThueUnitSolutionsEquivOfGL_coe (A : GL (Fin 2) ℤ)
    (F : BinaryCubicForm ℤ) (q : F.projectiveThueUnitSolutions) :
    (projectiveThueUnitSolutionsEquivOfGL A F q : ProjectiveIntPair) =
      ProjectiveIntPair.smulGL A⁻¹ q.1 := by rfl

@[simp] theorem projectiveThueUnitSolutionsEquivOfGL_symm_coe (A : GL (Fin 2) ℤ)
    (F : BinaryCubicForm ℤ) (q : (F.actMatrix A.1).projectiveThueUnitSolutions) :
    ((projectiveThueUnitSolutionsEquivOfGL A F).symm q : ProjectiveIntPair) =
      ProjectiveIntPair.smulGL A q.1 := by rfl

/-- `GL (Fin 2) ℤ`-equivalent binary cubic forms have bijective projective solution sets. -/
theorem IsGL2ZEquiv.projectiveThueUnitSolutions_equiv {F G : BinaryCubicForm ℤ}
    (h : F.IsGL2ZEquiv G) :
    Nonempty (F.projectiveThueUnitSolutions ≃ G.projectiveThueUnitSolutions) := by
  rw [isGL2ZEquiv_def] at h
  obtain ⟨A, ε, hε, rfl⟩ := h; rw [projectiveThueUnitSolutions_smul_unit hε]
  exact ⟨projectiveThueUnitSolutionsEquivOfGL A F⟩

/-- `HasAtMostProjectiveThueSolutions` is invariant under `GL (Fin 2) ℤ`-equivalence. -/
theorem IsGL2ZEquiv.hasAtMostProjectiveThueSolutions_iff {F G : BinaryCubicForm ℤ}
    (h : F.IsGL2ZEquiv G) (N : ℕ) :
    F.HasAtMostProjectiveThueSolutions N ↔ G.HasAtMostProjectiveThueSolutions N := by
  obtain ⟨e⟩ := h.projectiveThueUnitSolutions_equiv; exact finite_and_ncard_iff_of_equiv e N

/-- Bennett--Okazaki uniform cubic bound: every integral binary cubic form of nonzero
discriminant has at most $10$ projective Thue unit solutions. -/
def SatisfiesBennettOkazakiBound : Prop :=
  ∀ F : BinaryCubicForm ℤ, F.disc ≠ 0 → F.HasAtMostProjectiveThueSolutions 10

theorem satisfiesBennettOkazakiBound_def :
    SatisfiesBennettOkazakiBound ↔
      ∀ F : BinaryCubicForm ℤ, F.disc ≠ 0 → F.HasAtMostProjectiveThueSolutions 10 := by
  exact Iff.rfl

/-- Bennett--Okazaki large-discriminant cubic bound at threshold `D₀`: every integral binary
cubic form with `F.disc ≠ 0` and `D₀ ≤ F.disc.natAbs` has at most $7$ projective solutions. -/
def SatisfiesBennettOkazakiLargeDiscBound (D₀ : ℕ) : Prop :=
  ∀ F : BinaryCubicForm ℤ, F.disc ≠ 0 → D₀ ≤ F.disc.natAbs →
    F.HasAtMostProjectiveThueSolutions 7

theorem satisfiesBennettOkazakiLargeDiscBound_def (D₀ : ℕ) :
    SatisfiesBennettOkazakiLargeDiscBound D₀ ↔
      ∀ F : BinaryCubicForm ℤ, F.disc ≠ 0 → D₀ ≤ F.disc.natAbs →
        F.HasAtMostProjectiveThueSolutions 7 := by exact Iff.rfl

/-- Delone--Nagell bound: every integral binary cubic form with `F.disc < 0` has at most $5$
projective Thue unit solutions. -/
def SatisfiesDeloneNagellBound : Prop :=
  ∀ F : BinaryCubicForm ℤ, F.disc < 0 → F.HasAtMostProjectiveThueSolutions 5

theorem satisfiesDeloneNagellBound_def :
    SatisfiesDeloneNagellBound ↔
      ∀ F : BinaryCubicForm ℤ, F.disc < 0 → F.HasAtMostProjectiveThueSolutions 5 := by
  exact Iff.rfl

end BinaryCubicForm

/-! ### Part 3: Thue unit solutions and `GL (Fin 2) ℤ`-equivariance for binary quartic forms -/

namespace BinaryQuarticForm

/-- The set of affine integer solutions `(u, v) ∈ ℤ × ℤ` to `F(u, v) = ±1`. -/
def thueUnitSolutions (F : BinaryQuarticForm ℤ) : Set (ℤ × ℤ) :=
  {p | F.eval p.1 p.2 = 1 ∨ F.eval p.1 p.2 = -1}

theorem thueUnitSolutions_def (F : BinaryQuarticForm ℤ) :
    F.thueUnitSolutions = {p | F.eval p.1 p.2 = 1 ∨ F.eval p.1 p.2 = -1} := by rfl

@[simp, grind =] theorem mem_thueUnitSolutions (F : BinaryQuarticForm ℤ) (p : ℤ × ℤ) :
    p ∈ F.thueUnitSolutions ↔ F.eval p.1 p.2 = 1 ∨ F.eval p.1 p.2 = -1 := by exact Iff.rfl

theorem neg_mem_thueUnitSolutions (F : BinaryQuarticForm ℤ) (u v : ℤ) :
    (-u, -v) ∈ F.thueUnitSolutions ↔ (u, v) ∈ F.thueUnitSolutions := by
  simp only [mem_thueUnitSolutions, eval_neg]

@[simp] theorem thueUnitSolutions_neg_form (F : BinaryQuarticForm ℤ) :
    (-F).thueUnitSolutions = F.thueUnitSolutions := by
  ext ⟨u, v⟩; simp only [mem_thueUnitSolutions, eval_neg_form]; omega

/-- Scaling `F` by a unit `ε ∈ {-1, 1}` preserves `F.thueUnitSolutions`. -/
theorem thueUnitSolutions_smul_unit {ε : ℤ} (hε : ε ^ 2 = 1) (F : BinaryQuarticForm ℤ) :
    (ε • F).thueUnitSolutions = F.thueUnitSolutions := by
  rcases sq_eq_one_iff.mp hε with rfl | rfl
  · simp
  · rw [neg_one_smul, thueUnitSolutions_neg_form]

/-- Every integer solution `(u, v)` to `F(u, v) = ±1` is coprime. -/
theorem gcd_eq_one_of_mem_thueUnitSolutions {F : BinaryQuarticForm ℤ} {u v : ℤ}
    (h : (u, v) ∈ F.thueUnitSolutions) : Int.gcd u v = 1 :=
  gcd_eq_one_of_homog_unit (k := 4) (by decide) ((mem_thueUnitSolutions F (u, v)).mp h)
    fun g u₁ v₁ hu hv ↦ ⟨F.eval u₁ v₁, by rw [hu, hv, F.eval_smul_args]⟩

/-- Any unit solution `(u, v)` of `F` extends to `A : GL (Fin 2) ℤ` with
`(F.actMatrix A.1).a = F.eval u v`. -/
theorem exists_gl_actMatrix_a_eq_eval_of_mem_thueUnitSolutions {F : BinaryQuarticForm ℤ}
    {u v : ℤ} (h : (u, v) ∈ F.thueUnitSolutions) :
    ∃ A : GL (Fin 2) ℤ, (F.actMatrix A.1).a = F.eval u v := by
  have hg := gcd_eq_one_of_mem_thueUnitSolutions h; refine ⟨bezoutGL hg, ?_⟩
  rw [← eval_one_zero, eval_actMatrix, mul_one, mul_zero, add_zero, mul_one, mul_zero, add_zero,
    (bezoutGL_col0 hg).1, (bezoutGL_col0 hg).2]

/-- The set of projective integer pairs `[u : v]` representing solutions to `F(u, v) = ±1`. -/
def projectiveThueUnitSolutions (F : BinaryQuarticForm ℤ) : Set ProjectiveIntPair :=
  {q | ∃ p ∈ F.thueUnitSolutions, ProjectiveIntPair.mk p.1 p.2 = q}

theorem projectiveThueUnitSolutions_def (F : BinaryQuarticForm ℤ) :
    F.projectiveThueUnitSolutions =
      {q | ∃ p ∈ F.thueUnitSolutions, ProjectiveIntPair.mk p.1 p.2 = q} := by rfl

@[simp, grind =]
theorem mem_projectiveThueUnitSolutions_mk (F : BinaryQuarticForm ℤ) (u v : ℤ) :
    ProjectiveIntPair.mk u v ∈ F.projectiveThueUnitSolutions ↔
      F.eval u v = 1 ∨ F.eval u v = -1 :=
  mem_projective_mk_iff_of_neg (neg_mem_thueUnitSolutions F) u v

@[simp] theorem projectiveThueUnitSolutions_neg_form (F : BinaryQuarticForm ℤ) :
    (-F).projectiveThueUnitSolutions = F.projectiveThueUnitSolutions := by
  simp only [projectiveThueUnitSolutions_def, thueUnitSolutions_neg_form]

/-- Scaling `F` by a unit `ε ∈ {-1, 1}` preserves `F.projectiveThueUnitSolutions`. -/
theorem projectiveThueUnitSolutions_smul_unit {ε : ℤ} (hε : ε ^ 2 = 1)
    (F : BinaryQuarticForm ℤ) :
    (ε • F).projectiveThueUnitSolutions = F.projectiveThueUnitSolutions := by
  simp only [projectiveThueUnitSolutions_def, thueUnitSolutions_smul_unit hε]

/-- `F` has at most `N` projective Thue unit solutions (`Finite` and `ncard ≤ N`). -/
def HasAtMostProjectiveThueSolutions (F : BinaryQuarticForm ℤ) (N : ℕ) : Prop :=
  F.projectiveThueUnitSolutions.Finite ∧ F.projectiveThueUnitSolutions.ncard ≤ N

theorem hasAtMostProjectiveThueSolutions_def (F : BinaryQuarticForm ℤ) (N : ℕ) :
    F.HasAtMostProjectiveThueSolutions N ↔
      F.projectiveThueUnitSolutions.Finite ∧ F.projectiveThueUnitSolutions.ncard ≤ N := by
  exact Iff.rfl

/-- Monotonicity of `HasAtMostProjectiveThueSolutions` in the upper bound `N`. -/
theorem HasAtMostProjectiveThueSolutions.mono {F : BinaryQuarticForm ℤ} {M N : ℕ}
    (h : F.HasAtMostProjectiveThueSolutions M) (hMN : M ≤ N) :
    F.HasAtMostProjectiveThueSolutions N := ⟨h.1, h.2.trans hMN⟩

/-- Evaluating `F.actMatrix A.1` for `A : GL (Fin 2) ℤ` at the adjugate vector
`(A₁₁ u - A₀₁ v, -A₁₀ u + A₀₀ v)` recovers `F(u, v)` since `(det A)^4 = 1`. -/
theorem eval_actMatrix_inv_gl (A : GL (Fin 2) ℤ) (F : BinaryQuarticForm ℤ) (u v : ℤ) :
    (F.actMatrix A.1).eval (A.1 1 1 * u - A.1 0 1 * v) (-A.1 1 0 * u + A.1 0 0 * v) =
      F.eval u v := by
  rw [F.eval_actMatrix_adjugate A.1 u v,
    show A.1.det ^ 4 = 1 by calc A.1.det ^ 4 = (A.1.det ^ 2) ^ 2 := by ring
      _ = 1 := by rw [gl2z_det_sq A, one_pow], one_mul]

/-- Explicit bijection between the projective Thue unit solutions of `F` and `F.actMatrix A.1`
for `A : GL (Fin 2) ℤ`, induced by `ProjectiveIntPair.smulGL A⁻¹`. -/
def projectiveThueUnitSolutionsEquivOfGL (A : GL (Fin 2) ℤ) (F : BinaryQuarticForm ℤ) :
    F.projectiveThueUnitSolutions ≃ (F.actMatrix A.1).projectiveThueUnitSolutions :=
  ProjectiveIntPair.smulGLRestrictEquiv A
    (fun u v hq ↦ by
      rw [mem_projectiveThueUnitSolutions_mk, eval_actMatrix_inv_gl]
      rwa [mem_projectiveThueUnitSolutions_mk] at hq)
    (fun u v hq ↦ by
      rw [mem_projectiveThueUnitSolutions_mk]
      rwa [mem_projectiveThueUnitSolutions_mk, eval_actMatrix] at hq)

@[simp] theorem projectiveThueUnitSolutionsEquivOfGL_coe (A : GL (Fin 2) ℤ)
    (F : BinaryQuarticForm ℤ) (q : F.projectiveThueUnitSolutions) :
    (projectiveThueUnitSolutionsEquivOfGL A F q : ProjectiveIntPair) =
      ProjectiveIntPair.smulGL A⁻¹ q.1 := by rfl

@[simp] theorem projectiveThueUnitSolutionsEquivOfGL_symm_coe (A : GL (Fin 2) ℤ)
    (F : BinaryQuarticForm ℤ) (q : (F.actMatrix A.1).projectiveThueUnitSolutions) :
    ((projectiveThueUnitSolutionsEquivOfGL A F).symm q : ProjectiveIntPair) =
      ProjectiveIntPair.smulGL A q.1 := by rfl

/-- `GL (Fin 2) ℤ`-equivalent binary quartic forms have bijective projective solution sets. -/
theorem IsGL2ZEquiv.projectiveThueUnitSolutions_equiv {F G : BinaryQuarticForm ℤ}
    (h : F.IsGL2ZEquiv G) :
    Nonempty (F.projectiveThueUnitSolutions ≃ G.projectiveThueUnitSolutions) := by
  rw [isGL2ZEquiv_def] at h
  obtain ⟨A, ε, hε, rfl⟩ := h; rw [projectiveThueUnitSolutions_smul_unit hε]
  exact ⟨projectiveThueUnitSolutionsEquivOfGL A F⟩

/-- `HasAtMostProjectiveThueSolutions` is invariant under `GL (Fin 2) ℤ`-equivalence. -/
theorem IsGL2ZEquiv.hasAtMostProjectiveThueSolutions_iff {F G : BinaryQuarticForm ℤ}
    (h : F.IsGL2ZEquiv G) (N : ℕ) :
    F.HasAtMostProjectiveThueSolutions N ↔ G.HasAtMostProjectiveThueSolutions N := by
  obtain ⟨e⟩ := h.projectiveThueUnitSolutions_equiv; exact finite_and_ncard_iff_of_equiv e N

/-- Large-discriminant quartic Thue bound at threshold `D₀`: every integral binary quartic
form with `F.disc ≠ 0`, `ℚ`-irreducible dehomogenization, and `D₀ ≤ F.disc.natAbs` has
at most $26$ projective Thue unit solutions. -/
def SatisfiesQuarticThueLargeDiscBound (D₀ : ℕ) : Prop :=
  ∀ F : BinaryQuarticForm ℤ, F.disc ≠ 0 →
    Irreducible (F.toPoly.map (Int.castRingHom ℚ)) →
    D₀ ≤ F.disc.natAbs → F.HasAtMostProjectiveThueSolutions 26

theorem satisfiesQuarticThueLargeDiscBound_def (D₀ : ℕ) :
    SatisfiesQuarticThueLargeDiscBound D₀ ↔
      ∀ F : BinaryQuarticForm ℤ, F.disc ≠ 0 →
        Irreducible (F.toPoly.map (Int.castRingHom ℚ)) →
        D₀ ≤ F.disc.natAbs → F.HasAtMostProjectiveThueSolutions 26 := by exact Iff.rfl

/-- Akhtari negative-discriminant quartic Thue bound at threshold `D₀`: every integral binary
quartic form with `F.disc < 0`, `ℚ`-irreducible dehomogenization, and `D₀ ≤ F.disc.natAbs` has
at most $14$ projective Thue unit solutions. -/
def SatisfiesAkhtariNegDiscBound (D₀ : ℕ) : Prop :=
  ∀ F : BinaryQuarticForm ℤ, F.disc < 0 →
    Irreducible (F.toPoly.map (Int.castRingHom ℚ)) →
    D₀ ≤ F.disc.natAbs → F.HasAtMostProjectiveThueSolutions 14

theorem satisfiesAkhtariNegDiscBound_def (D₀ : ℕ) :
    SatisfiesAkhtariNegDiscBound D₀ ↔
      ∀ F : BinaryQuarticForm ℤ, F.disc < 0 →
        Irreducible (F.toPoly.map (Int.castRingHom ℚ)) →
        D₀ ≤ F.disc.natAbs → F.HasAtMostProjectiveThueSolutions 14 := by exact Iff.rfl

end BinaryQuarticForm

/-! ### Part 4: Multiplicative fiber-counting bounds and concrete `[Nontrivial]` witnesses -/

/-- **Multiplicative fiber-counting bound (type version).** If `f : α → β` maps `α` into a
finite set `S` (`S.ncard ≤ C₁`) and each fiber `f ⁻¹' {b}` (`b ∈ S`) is finite with
`ncard ≤ C₂`, then `α` is finite and `Nat.card α ≤ C₁ * C₂`. -/
theorem finite_and_natCard_le_mul_of_fiber_bound {α β : Type*} (f : α → β) (S : Set β)
    (C₁ C₂ : ℕ) (hS_fin : S.Finite) (hS_card : S.ncard ≤ C₁)
    (h_range : ∀ a : α, f a ∈ S)
    (h_fiber : ∀ b ∈ S, (f ⁻¹' {b}).Finite ∧ (f ⁻¹' {b}).ncard ≤ C₂) :
    Finite α ∧ Nat.card α ≤ C₁ * C₂ := by
  classical
  have : Fintype S := hS_fin.fintype
  have : ∀ b : S, Fintype (f ⁻¹' {b.1}) := fun b ↦ (h_fiber b.1 b.2).1.fintype
  let e : α ≃ Σ b : S, (f ⁻¹' {b.1}) :=
    { toFun := fun a ↦ ⟨⟨f a, h_range a⟩, ⟨a, rfl⟩⟩, invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := by rintro ⟨⟨b, hb⟩, ⟨a, ha⟩⟩; cases ha; rfl }
  refine ⟨Finite.of_equiv _ e.symm, ?_⟩
  have hS_fintype : Fintype.card S = S.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  calc Nat.card α = Nat.card (Σ b : S, (f ⁻¹' {b.1})) := Nat.card_congr e
    _ = Fintype.card (Σ b : S, (f ⁻¹' {b.1})) := Nat.card_eq_fintype_card
    _ = ∑ b : S, Fintype.card (f ⁻¹' {b.1}) := Fintype.card_sigma
    _ = ∑ b : S, (f ⁻¹' {b.1}).ncard := Finset.sum_congr rfl fun b _ ↦ by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    _ ≤ ∑ _b : S, C₂ := Finset.sum_le_sum fun b _ ↦ (h_fiber b.1 b.2).2
    _ = S.ncard * C₂ := by simp [hS_fintype]
    _ ≤ C₁ * C₂ := Nat.mul_le_mul_right C₂ hS_card

/-- **Multiplicative fiber-counting bound (set version).** If `f : α → β` maps `T` into a
finite set `S` (`S.ncard ≤ C₁`) and each fiber `T ∩ f ⁻¹' {b}` (`b ∈ S`) is finite with
`ncard ≤ C₂`, then `T` is finite and `T.ncard ≤ C₁ * C₂`. -/
theorem finite_and_ncard_le_mul_of_fiber_bound {α β : Type*} (f : α → β) (T : Set α)
    (S : Set β) (C₁ C₂ : ℕ) (hS_fin : S.Finite) (hS_card : S.ncard ≤ C₁)
    (h_maps : Set.MapsTo f T S)
    (h_fiber : ∀ b ∈ S, (T ∩ f ⁻¹' {b}).Finite ∧ (T ∩ f ⁻¹' {b}).ncard ≤ C₂) :
    T.Finite ∧ T.ncard ≤ C₁ * C₂ := by
  have hres := finite_and_natCard_le_mul_of_fiber_bound (fun x : T ↦ f x.1) S C₁ C₂ hS_fin
    hS_card (fun x ↦ h_maps x.2) (fun b hb ↦ by
      let e : ↑((fun x : T ↦ f x.1) ⁻¹' {b}) ≃ ↑(T ∩ f ⁻¹' {b}) :=
        { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
          invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      exact (finite_and_ncard_iff_of_equiv e C₂).mpr (h_fiber b hb))
  exact ⟨Set.finite_coe_iff.mp hres.1, by rw [← Nat.card_coe_set_eq]; exact hres.2⟩

private lemma mk_one_zero_ne_zero_one : ProjectiveIntPair.mk 1 0 ≠ ProjectiveIntPair.mk 0 1 := by
  intro h; rw [ProjectiveIntPair.mk_eq_iff] at h; omega

private lemma mk_one_injective : Function.Injective (fun v : ℤ ↦ ProjectiveIntPair.mk 1 v) := by
  intro v₁ v₂ h; rw [ProjectiveIntPair.mk_eq_iff] at h; omega

/-- Exact projective Thue unit solution set of $F(u, v) = u^3 + v^3$: `[1 : 0]` and `[0 : 1]`. -/
theorem BinaryCubicForm.projectiveThueUnitSolutions_mk_one_zero_zero_one :
    (⟨1, 0, 0, 1⟩ : BinaryCubicForm ℤ).projectiveThueUnitSolutions =
      {ProjectiveIntPair.mk 1 0, ProjectiveIntPair.mk 0 1} := by
  ext q; obtain ⟨u, v, rfl⟩ := ProjectiveIntPair.exists_mk q
  rw [mem_projectiveThueUnitSolutions_mk, eval_mk, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    have hpos : ∀ a b : ℤ, a ^ 3 + b ^ 3 = 1 → (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
      intro a b hab
      have hfac : (a + b) * (a ^ 2 - a * b + b ^ 2) = 1 := by linarith
      have hnn : 0 ≤ a ^ 2 - a * b + b ^ 2 := by nlinarith
      have hsum : a + b = 1 := by
        have : 0 < a + b := by nlinarith [hfac, hnn]
        have : 0 < a ^ 2 - a * b + b ^ 2 := by nlinarith [hfac, hnn]
        nlinarith [hfac]
      have hquad : a ^ 2 - a * b + b ^ 2 = 1 := by nlinarith [hsum, hfac]
      rcases mul_eq_zero.mp (show 3 * a * (a - 1) = 0 by nlinarith [hsum, hquad]) with h3a | ha1 <;>
        [right; left] <;> omega
    rcases (show u ^ 3 + v ^ 3 = 1 ∨ (-u) ^ 3 + (-v) ^ 3 = 1 by
        rcases h with h1 | h1 <;> [left; right] <;> linarith) with h1 | h1
    · rcases hpos u v h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · rcases hpos (-u) (-v) h1 with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
        [left; right] <;> (rw [ProjectiveIntPair.mk_eq_iff]; right; omega)
  · rintro (h | h) <;> rw [ProjectiveIntPair.mk_eq_iff] at h <;>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

/-- Non-vacuity witness: $F(u, v) = u^3 + v^3$ has at most $2$ projective Thue unit solutions. -/
theorem BinaryCubicForm.hasAtMostProjectiveThueSolutions_mk_one_zero_zero_one :
    (⟨1, 0, 0, 1⟩ : BinaryCubicForm ℤ).HasAtMostProjectiveThueSolutions 2 := by
  rw [hasAtMostProjectiveThueSolutions_def, projectiveThueUnitSolutions_mk_one_zero_zero_one]
  exact ⟨Set.toFinite _, by rw [Set.ncard_pair mk_one_zero_ne_zero_one]⟩

/-- Sharpness witness: $F(u, v) = u^3 + v^3$ fails the bound of $1$ projective unit solution. -/
theorem BinaryCubicForm.not_hasAtMostProjectiveThueSolutions_mk_one_zero_zero_one :
    ¬ (⟨1, 0, 0, 1⟩ : BinaryCubicForm ℤ).HasAtMostProjectiveThueSolutions 1 := by
  rw [hasAtMostProjectiveThueSolutions_def, projectiveThueUnitSolutions_mk_one_zero_zero_one,
    Set.ncard_pair mk_one_zero_ne_zero_one]; omega

/-- Non-vacuity of the finiteness guard: $F(u, v) = u^3$ fails every finite bound `N`. -/
theorem BinaryCubicForm.not_hasAtMostProjectiveThueSolutions_mk_one_zero_zero_zero (N : ℕ) :
    ¬ (⟨1, 0, 0, 0⟩ : BinaryCubicForm ℤ).HasAtMostProjectiveThueSolutions N := by
  rintro ⟨hfin, _⟩
  exact (Set.infinite_range_of_injective mk_one_injective) (hfin.subset <| by
    rintro _ ⟨v, rfl⟩; rw [mem_projectiveThueUnitSolutions_mk, eval_mk]; left; ring)

/-- Exact projective Thue unit solution set of $F(u, v) = u^4 + v^4$: `[1 : 0]` and `[0 : 1]`. -/
theorem BinaryQuarticForm.projectiveThueUnitSolutions_mk_one_zero_zero_zero_one :
    (⟨1, 0, 0, 0, 1⟩ : BinaryQuarticForm ℤ).projectiveThueUnitSolutions =
      {ProjectiveIntPair.mk 1 0, ProjectiveIntPair.mk 0 1} := by
  ext q; obtain ⟨u, v, rfl⟩ := ProjectiveIntPair.exists_mk q
  rw [mem_projectiveThueUnitSolutions_mk, eval_mk, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    have hu4 : 0 ≤ u ^ 4 := by positivity
    have hv4 : 0 ≤ v ^ 4 := by positivity
    have huv : u ^ 4 + v ^ 4 = 1 := by rcases h with h1 | h1 <;> linarith
    by_cases hu : u = 0
    · subst hu
      rcases sq_eq_one_iff.mp (show v ^ 2 = 1 by nlinarith [sq_nonneg v]) with rfl | rfl
      · right; rfl
      · right; rw [ProjectiveIntPair.mk_eq_iff]; right; omega
    · have hu2 : 1 ≤ u ^ 2 := by have := sq_pos_of_ne_zero hu; omega
      have hv0 : v = 0 := by by_contra hv; have := sq_pos_of_ne_zero hv; nlinarith
      subst hv0
      rcases sq_eq_one_iff.mp (show u ^ 2 = 1 by nlinarith [sq_nonneg u]) with rfl | rfl
      · left; rfl
      · left; rw [ProjectiveIntPair.mk_eq_iff]; right; omega
  · rintro (h | h) <;> rw [ProjectiveIntPair.mk_eq_iff] at h <;>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

/-- Non-vacuity witness: $F(u, v) = u^4 + v^4$ has at most $2$ projective Thue unit solutions. -/
theorem BinaryQuarticForm.hasAtMostProjectiveThueSolutions_mk_one_zero_zero_zero_one :
    (⟨1, 0, 0, 0, 1⟩ : BinaryQuarticForm ℤ).HasAtMostProjectiveThueSolutions 2 := by
  rw [hasAtMostProjectiveThueSolutions_def, projectiveThueUnitSolutions_mk_one_zero_zero_zero_one]
  exact ⟨Set.toFinite _, by rw [Set.ncard_pair mk_one_zero_ne_zero_one]⟩

/-- Sharpness witness: $F(u, v) = u^4 + v^4$ fails the bound of $1$ projective unit solution. -/
theorem BinaryQuarticForm.not_hasAtMostProjectiveThueSolutions_mk_one_zero_zero_zero_one :
    ¬ (⟨1, 0, 0, 0, 1⟩ : BinaryQuarticForm ℤ).HasAtMostProjectiveThueSolutions 1 := by
  rw [hasAtMostProjectiveThueSolutions_def, projectiveThueUnitSolutions_mk_one_zero_zero_zero_one,
    Set.ncard_pair mk_one_zero_ne_zero_one]; omega

/-- Non-vacuity of the finiteness guard: $F(u, v) = u^4$ fails every finite bound `N`. -/
theorem BinaryQuarticForm.not_hasAtMostProjectiveThueSolutions_mk_one_zero_zero_zero_zero
    (N : ℕ) :
    ¬ (⟨1, 0, 0, 0, 0⟩ : BinaryQuarticForm ℤ).HasAtMostProjectiveThueSolutions N := by
  rintro ⟨hfin, _⟩
  exact (Set.infinite_range_of_injective mk_one_injective) (hfin.subset <| by
    rintro _ ⟨v, rfl⟩; rw [mem_projectiveThueUnitSolutions_mk, eval_mk]; left; ring)

end PaperLib
