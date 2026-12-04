module

public import PaperLib.AlgebraicGeometry.Surface.DelPezzo.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Projectivization.Action
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

import PaperLib.AlgebraicGeometry.Surface.DelPezzo.Classification
import TauCeti.RingTheory.MvPolynomial.OrderAt

/-!
# Del Pezzo General Position, Formal Multiplicity Filtration, and Rational Configurations

On $\mathbb{P}^2(\mathbb{C}) = \mathbb{P}\,\mathbb{C}(\mathrm{Fin}\,3 \to \mathbb{C})$, a
configuration $p : \mathrm{Fin}\,r \to \mathbb{P}^2(\mathbb{C})$ ($0 \le r \le 8$) lies in del
Pezzo general position when its points are pairwise distinct, no three lie on a line, no six lie
on a conic, and no eight lie on a plane cubic singular at one of them. We develop scale-invariant
vanishing `projPolyVanishes`, formal multiplicity `HasProjMultiplicityAtLeast`, the affine and
blow-up divisibility filtration, the effective ADE $(-2)$-root characterization, $\mathrm{GL}_3$ and
$\mathrm{PGL}_3$ invariance, four-point normalization, an explicit rational configuration, and
sharpness counterexamples.

## Main declarations

* `AlgebraicGeometry.projPolyVanishes`, `AlgebraicGeometry.HasProjMultiplicityAtLeast`,
  `AlgebraicGeometry.projAffineChartPoly`, `AlgebraicGeometry.projBlowupChartPoly`,
  `AlgebraicGeometry.hasProjMultiplicityAtLeast_iff_affine_or_blowup`,
  `AlgebraicGeometry.hasProjMultiplicityAtLeast_iff_length_eq_sub_one`,
  `AlgebraicGeometry.aeval_zero_X_of_projBlowupChartPoly_eq_mul`,
  `AlgebraicGeometry.aeval_zero_X_eq_zero_iff_hasProjMultiplicityAtLeast_succ`.
* `AlgebraicGeometry.IsInDelPezzoGeneralPosition`,
  `AlgebraicGeometry.isInDelPezzoGeneralPosition_iff_no_effective_root`,
  `AlgebraicGeometry.stdFourPoints`, `AlgebraicGeometry.exists_linearEquiv_comp_stdFourPoints`,
  `AlgebraicGeometry.existsUnique_pgl_smul_stdFourPoints`.
* `AlgebraicGeometry.explicitGeneralPositionEight`, `AlgebraicGeometry.explicitGeneralPosition`,
  `AlgebraicGeometry.isInDelPezzoGeneralPosition_explicitGeneralPositionEight`,
  `AlgebraicGeometry.collinearThreePoints`, `AlgebraicGeometry.conicSixPoints`,
  `AlgebraicGeometry.nodalCubicEightPoints`.
-/

public section

open scoped LinearAlgebra.Projectivization Matrix MatrixGroups

namespace AlgebraicGeometry

section MultiplicityFiltration

/-- Scale-invariant vanishing of $F \in \mathbb{C}[X_0, X_1, X_2]$ along $L_p \setminus \{0\}$. -/
def projPolyVanishes (F : MvPolynomial (Fin 3) ℂ) (p : ℙ ℂ (Fin 3 → ℂ)) : Prop :=
  ∀ v ∈ p.submodule, v ≠ 0 → MvPolynomial.eval v F = 0

/-- Definitional unfolding of `projPolyVanishes`. -/
theorem projPolyVanishes_def (F : MvPolynomial (Fin 3) ℂ) (p : ℙ ℂ (Fin 3 → ℂ)) :
    projPolyVanishes F p = (∀ v ∈ p.submodule, v ≠ 0 → MvPolynomial.eval v F = 0) := by rfl

/-- Projective vanishing at `[v]` unfolds to vanishing on all nonzero scalar multiples of `v`. -/
@[simp, grind =] theorem projPolyVanishes_mk_iff (F : MvPolynomial (Fin 3) ℂ)
    (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    projPolyVanishes F (Projectivization.mk ℂ v hv) ↔
      ∀ c : ℂˣ, MvPolynomial.eval (c • v) F = 0 := by
  simp only [projPolyVanishes_def, Projectivization.submodule_mk, Submodule.mem_span_singleton]
  refine ⟨fun h c ↦ h (c • v) ⟨(c : ℂ), rfl⟩ (smul_ne_zero c.ne_zero hv),
    fun h w ⟨c, hc_eq⟩ hw ↦ ?_⟩
  subst hc_eq; exact h (Units.mk0 c fun hc0 ↦ hw (by simp [hc0]))

/-- For homogeneous $F$, projective vanishing at $[v]$ is `MvPolynomial.eval v F = 0`. -/
theorem projPolyVanishes_mk_iff_of_isHomogeneous {F : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    projPolyVanishes F (Projectivization.mk ℂ v hv) ↔ MvPolynomial.eval v F = 0 := by
  rw [projPolyVanishes_mk_iff]
  exact ⟨fun h ↦ by simpa using h 1, fun h c ↦ by rw [Units.smul_def, hF.eval_smul, h, mul_zero]⟩

/-- For homogeneous $F$, projective vanishing at $p$ is `MvPolynomial.eval p.rep F = 0`. -/
theorem projPolyVanishes_iff_eval_rep {F : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) (p : ℙ ℂ (Fin 3 → ℂ)) :
    projPolyVanishes F p ↔ MvPolynomial.eval p.rep F = 0 := by
  conv_lhs => rw [← p.mk_rep]
  exact projPolyVanishes_mk_iff_of_isHomogeneous hF p.rep p.rep_ne_zero

/-- The zero polynomial vanishes at every projective point. -/
@[simp] theorem projPolyVanishes_zero (p : ℙ ℂ (Fin 3 → ℂ)) :
    projPolyVanishes 0 p := fun _ _ _ ↦ by simp

/-- Formal partial-derivative multiplicity on $\mathbb{P}^2(\mathbb{C})$. -/
def HasProjMultiplicityAtLeast (F : MvPolynomial (Fin 3) ℂ) (p : ℙ ℂ (Fin 3 → ℂ)) (m : ℕ) : Prop :=
  ∀ v ∈ p.submodule, v ≠ 0 → ∀ l : List (Fin 3), l.length < m →
    MvPolynomial.eval v (l.foldr (fun i q ↦ MvPolynomial.pderiv i q) F) = 0

/-- Definitional unfolding of `HasProjMultiplicityAtLeast`. -/
theorem hasProjMultiplicityAtLeast_def (F : MvPolynomial (Fin 3) ℂ) (p : ℙ ℂ (Fin 3 → ℂ)) (m : ℕ) :
    HasProjMultiplicityAtLeast F p m =
      (∀ v ∈ p.submodule, v ≠ 0 → ∀ l : List (Fin 3), l.length < m →
        MvPolynomial.eval v (l.foldr (fun i q ↦ MvPolynomial.pderiv i q) F) = 0) := by rfl

/-- Projective multiplicity at `[v]` unfolds to iterated derivative vanishing along `ℂˣ • v`. -/
@[simp, grind =] theorem hasProjMultiplicityAtLeast_mk_iff (F : MvPolynomial (Fin 3) ℂ)
    (v : Fin 3 → ℂ) (hv : v ≠ 0) (m : ℕ) :
    HasProjMultiplicityAtLeast F (Projectivization.mk ℂ v hv) m ↔
      ∀ c : ℂˣ, ∀ l : List (Fin 3), l.length < m →
        MvPolynomial.eval (c • v) (l.foldr (fun i q ↦ MvPolynomial.pderiv i q) F) = 0 := by
  simp only [hasProjMultiplicityAtLeast_def, Projectivization.submodule_mk,
    Submodule.mem_span_singleton]
  refine ⟨fun h c ↦ h (c • v) ⟨(c : ℂ), rfl⟩ (smul_ne_zero c.ne_zero hv),
    fun h w ⟨c, hc_eq⟩ hw ↦ ?_⟩
  subst hc_eq; exact h (Units.mk0 c fun hc0 ↦ hw (by simp [hc0]))

private lemma isHomogeneous_foldr_pderiv {F : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) (l : List (Fin 3)) :
    (l.foldr (fun i q ↦ MvPolynomial.pderiv i q) F).IsHomogeneous (d - l.length) := by
  induction l with
  | nil => simpa using hF
  | cons _ _ ih => simpa [List.foldr_cons, List.length_cons, Nat.sub_sub] using ih.pderiv

/-- For homogeneous $F$, `HasProjMultiplicityAtLeast` at $[v]$ is detected at $v$. -/
theorem hasProjMultiplicityAtLeast_mk_iff_of_isHomogeneous {F : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) (v : Fin 3 → ℂ) (hv : v ≠ 0) (m : ℕ) :
    HasProjMultiplicityAtLeast F (Projectivization.mk ℂ v hv) m ↔ ∀ l : List (Fin 3),
      l.length < m → MvPolynomial.eval v (l.foldr (fun i q ↦ MvPolynomial.pderiv i q) F) = 0 := by
  rw [hasProjMultiplicityAtLeast_mk_iff]
  refine ⟨fun h l hl ↦ by simpa using h 1 l hl, fun h c l hl ↦ ?_⟩
  rw [Units.smul_def, (isHomogeneous_foldr_pderiv hF l).eval_smul, h l hl, mul_zero]

/-- For homogeneous $F$, `HasProjMultiplicityAtLeast F p m` is tested at `p.rep`. -/
theorem hasProjMultiplicityAtLeast_iff_eval_rep {F : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) (p : ℙ ℂ (Fin 3 → ℂ)) (m : ℕ) :
    HasProjMultiplicityAtLeast F p m ↔ ∀ l : List (Fin 3), l.length < m →
      MvPolynomial.eval p.rep (l.foldr (fun i q ↦ MvPolynomial.pderiv i q) F) = 0 := by
  conv_lhs => rw [← p.mk_rep]
  exact hasProjMultiplicityAtLeast_mk_iff_of_isHomogeneous hF p.rep p.rep_ne_zero m

/-- Every polynomial has formal multiplicity at least `0` at every point. -/
@[simp] theorem hasProjMultiplicityAtLeast_zero_right (F : MvPolynomial (Fin 3) ℂ)
    (p : ℙ ℂ (Fin 3 → ℂ)) : HasProjMultiplicityAtLeast F p 0 :=
  fun _ _ _ _ hl ↦ absurd hl (Nat.not_lt_zero _)

/-- The zero polynomial has formal multiplicity at least `m` for every `m`. -/
@[simp] theorem hasProjMultiplicityAtLeast_zero_left (p : ℙ ℂ (Fin 3 → ℂ)) (m : ℕ) :
    HasProjMultiplicityAtLeast 0 p m := by
  have h0 : ∀ l : List (Fin 3),
      l.foldr (fun i q ↦ MvPolynomial.pderiv i q) (0 : MvPolynomial (Fin 3) ℂ) = 0 := fun l ↦ by
    induction l with | nil => rfl | cons _ _ ih => simp [ih]
  exact fun _ _ _ l _ ↦ by simp [h0 l]

/-- Multiplicity at least `1` at `p` is equivalent to `projPolyVanishes F p`. -/
@[simp, grind =] theorem hasProjMultiplicityAtLeast_one_iff (F : MvPolynomial (Fin 3) ℂ)
    (p : ℙ ℂ (Fin 3 → ℂ)) : HasProjMultiplicityAtLeast F p 1 ↔ projPolyVanishes F p := by
  simp only [hasProjMultiplicityAtLeast_def, projPolyVanishes_def, Nat.lt_one_iff,
    List.length_eq_zero_iff]
  exact forall₃_congr fun _ _ _ ↦ ⟨fun h ↦ h [] rfl, fun h l hl ↦ by subst hl; exact h⟩

/-- Monotonicity of `HasProjMultiplicityAtLeast` in the multiplicity bound. -/
theorem HasProjMultiplicityAtLeast.mono {F : MvPolynomial (Fin 3) ℂ} {p : ℙ ℂ (Fin 3 → ℂ)}
    {m₁ m₂ : ℕ} (h : HasProjMultiplicityAtLeast F p m₂) (hm : m₁ ≤ m₂) :
    HasProjMultiplicityAtLeast F p m₁ :=
  fun v hv hv0 l hl ↦ h v hv hv0 l (lt_of_lt_of_le hl hm)

private lemma le_orderAt_iff_forall_foldr_pderiv {F : MvPolynomial (Fin 3) ℂ}
    {v : Fin 3 → ℂ} {m : ℕ} :
    (m : ℕ∞) ≤ F.orderAt v ↔
      ∀ l : List (Fin 3), l.length < m →
        MvPolynomial.eval v (l.foldr (fun i q ↦ MvPolynomial.pderiv i q) F) = 0 := by
  have hrev : ∀ l : List (Fin 3), l.foldr (fun i q ↦ MvPolynomial.pderiv i q) F =
      l.reverse.foldl (fun q i ↦ MvPolynomial.pderiv i q) F := fun l ↦ by
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.foldr_cons, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih]
  rw [MvPolynomial.le_orderAt_iff_eval_foldl_pderiv]
  refine ⟨fun h l hl ↦ hrev l ▸ h l.reverse (by simpa using hl), fun h l hl ↦ ?_⟩
  have := h l.reverse (by simpa using hl)
  rwa [hrev, List.reverse_reverse] at this

private lemma hasProjMultiplicityAtLeast_iff_le_orderAt {F : MvPolynomial (Fin 3) ℂ}
    {p : ℙ ℂ (Fin 3 → ℂ)} {m : ℕ} :
    HasProjMultiplicityAtLeast F p m ↔
      ∀ v ∈ p.submodule, v ≠ 0 → (m : ℕ∞) ≤ F.orderAt v := by
  simp only [hasProjMultiplicityAtLeast_def, le_orderAt_iff_forall_foldr_pderiv]

/-- Superadditivity of projective formal multiplicity under polynomial multiplication. -/
theorem HasProjMultiplicityAtLeast.mul {F G : MvPolynomial (Fin 3) ℂ}
    {p : ℙ ℂ (Fin 3 → ℂ)} {m₁ m₂ : ℕ}
    (hF : HasProjMultiplicityAtLeast F p m₁) (hG : HasProjMultiplicityAtLeast G p m₂) :
    HasProjMultiplicityAtLeast (F * G) p (m₁ + m₂) := by
  rw [hasProjMultiplicityAtLeast_iff_le_orderAt] at hF hG ⊢
  intro v hv hv0; rw [MvPolynomial.orderAt_mul, Nat.cast_add]
  exact add_le_add (hF v hv hv0) (hG v hv hv0)

/-- Invariance of `HasProjMultiplicityAtLeast` under $A \in \mathrm{GL}_3(\mathbb{C})$. -/
@[simp, grind =] theorem hasProjMultiplicityAtLeast_linearSubst_iff
    (A : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) (F : MvPolynomial (Fin 3) ℂ)
    (p : ℙ ℂ (Fin 3 → ℂ)) (m : ℕ) :
    HasProjMultiplicityAtLeast (MvPolynomial.linearSubst (LinearMap.toMatrix' A.toLinearMap) F)
        p m ↔
      HasProjMultiplicityAtLeast F (Projectivization.map A.toLinearMap A.injective p) m := by
  have hord : ∀ (B : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) (G : MvPolynomial (Fin 3) ℂ) (x : Fin 3 → ℂ),
      G.orderAt (B x) ≤ (MvPolynomial.linearSubst (LinearMap.toMatrix' B) G).orderAt x := by
    intro B G x
    have h1 := MvPolynomial.orderAt_le_orderAt_aeval
      (fun i ↦ ∑ j : Fin 3, MvPolynomial.C (LinearMap.toMatrix' B i j) * MvPolynomial.X j) x G
    have hev : (fun i ↦ MvPolynomial.eval x
        (∑ j : Fin 3, MvPolynomial.C (LinearMap.toMatrix' B i j) * MvPolynomial.X j)) = B x := by
      ext i; simpa [Matrix.mulVec, dotProduct] using congrFun (LinearMap.toMatrix'_mulVec B x) i
    rwa [hev, ← MvPolynomial.linearSubst_eq_aeval] at h1
  have hord_eq : ∀ x : Fin 3 → ℂ,
      (MvPolynomial.linearSubst (LinearMap.toMatrix' A.toLinearMap) F).orderAt x =
        F.orderAt (A x) := fun x ↦ le_antisymm (by
    simpa [← MvPolynomial.linearSubst_mul_apply, ← LinearMap.toMatrix'_comp, A.comp_symm] using
      hord A.symm.toLinearMap
        (MvPolynomial.linearSubst (LinearMap.toMatrix' A.toLinearMap) F) (A x))
    (hord A.toLinearMap F x)
  rw [hasProjMultiplicityAtLeast_iff_le_orderAt, hasProjMultiplicityAtLeast_iff_le_orderAt]
  induction p using Projectivization.ind with | h v hv =>
  simp only [Projectivization.map_mk, Projectivization.submodule_mk, Submodule.mem_span_singleton]
  refine ⟨fun h w ⟨c, hw⟩ hw0 ↦ ?_, fun h w ⟨c, hw⟩ hw0 ↦ ?_⟩ <;> subst hw
  · simpa [hord_eq, map_smul] using
      h (c • v) ⟨c, rfl⟩ (smul_ne_zero (fun hc0 ↦ hw0 (by simp [hc0])) hv)
  · rw [hord_eq, map_smul]
    exact h (c • A v) ⟨c, rfl⟩
      (smul_ne_zero (fun hc0 ↦ hw0 (by simp [hc0])) (map_zero A ▸ A.injective.ne hv))

/-- Invariance of `projPolyVanishes` under $A \in \mathrm{GL}_3(\mathbb{C})$. -/
@[simp, grind =] theorem projPolyVanishes_linearSubst_iff
    (A : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) (F : MvPolynomial (Fin 3) ℂ) (p : ℙ ℂ (Fin 3 → ℂ)) :
    projPolyVanishes (MvPolynomial.linearSubst (LinearMap.toMatrix' A.toLinearMap) F) p ↔
      projPolyVanishes F (Projectivization.map A.toLinearMap A.injective p) := by
  rw [← hasProjMultiplicityAtLeast_one_iff, ← hasProjMultiplicityAtLeast_one_iff,
    hasProjMultiplicityAtLeast_linearSubst_iff]

/-- By Euler's identity, for homogeneous $F$ of degree $d$ and $1 \le m \le d + 1$, multiplicity
at least $m$ at $p$ is equivalent to vanishing of all partial derivatives of order $m - 1$. -/
theorem hasProjMultiplicityAtLeast_iff_length_eq_sub_one {F : MvPolynomial (Fin 3) ℂ} {d m : ℕ}
    (hF : F.IsHomogeneous d) (hm : 1 ≤ m) (hmd : m ≤ d + 1) (p : ℙ ℂ (Fin 3 → ℂ)) :
    HasProjMultiplicityAtLeast F p m ↔ ∀ l : List (Fin 3), l.length = m - 1 →
      MvPolynomial.eval p.rep (l.foldr (fun i q ↦ MvPolynomial.pderiv i q) F) = 0 := by
  rw [hasProjMultiplicityAtLeast_iff_eval_rep hF]
  refine ⟨fun h l hl ↦ h l (by omega), fun h ↦ ?_⟩
  have hstep : ∀ s : ℕ, s ≤ m - 1 → ∀ l : List (Fin 3), l.length = m - 1 - s →
      MvPolynomial.eval p.rep (l.foldr (fun i q ↦ MvPolynomial.pderiv i q) F) = 0 := by
    intro s; induction s with
    | zero => intro _ l hl; exact h l (by omega)
    | succ s ih =>
      intro hs l hl
      let G := l.foldr (fun i q ↦ MvPolynomial.pderiv i q) F
      have heuler := congrArg (MvPolynomial.eval p.rep)
        (isHomogeneous_foldr_pderiv hF l).sum_X_mul_pderiv
      rw [map_sum, map_nsmul, nsmul_eq_mul, Finset.sum_eq_zero fun i _ ↦ by
        have hi0 : MvPolynomial.eval p.rep (MvPolynomial.pderiv i G) = 0 :=
          ih (by omega) (i :: l) (by simp [hl]; omega)
        rw [map_mul, hi0, mul_zero]] at heuler
      exact (mul_eq_zero.mp heuler.symm).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  exact fun l hl ↦ hstep (m - 1 - l.length) (by omega) l (by omega)

/-- For homogeneous $F$, multiplicity $\ge 2$ at $p$ iff $F$ and all `pderiv j F` vanish at `p`. -/
theorem hasProjMultiplicityAtLeast_two_iff_of_isHomogeneous {F : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) (p : ℙ ℂ (Fin 3 → ℂ)) :
    HasProjMultiplicityAtLeast F p 2 ↔ MvPolynomial.eval p.rep F = 0 ∧
      ∀ j : Fin 3, MvPolynomial.eval p.rep (MvPolynomial.pderiv j F) = 0 := by
  rw [hasProjMultiplicityAtLeast_iff_eval_rep hF]
  refine ⟨fun h ↦ ⟨h [] (by simp), fun j ↦ h [j] (by simp)⟩, fun ⟨h0, h1⟩ l hl ↦ ?_⟩
  match l with | [] => exact h0 | [j] => exact h1 j | _ :: _ :: _ => simp at hl

/-- For homogeneous $F$ of degree $d \ge 1$, multiplicity $\ge 2$ iff all `pderiv j F` vanish. -/
theorem hasProjMultiplicityAtLeast_two_iff_forall_pderiv {F : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) (hd : 1 ≤ d) (p : ℙ ℂ (Fin 3 → ℂ)) :
    HasProjMultiplicityAtLeast F p 2 ↔
      ∀ j : Fin 3, MvPolynomial.eval p.rep (MvPolynomial.pderiv j F) = 0 := by
  rw [hasProjMultiplicityAtLeast_iff_length_eq_sub_one hF (by omega) (by omega)]
  refine ⟨fun h j ↦ h [j] rfl, fun h l hl ↦ ?_⟩
  match l with | [j] => exact h j | [] => simp at hl | _ :: _ :: _ => simp at hl

/-- Affine dehomogenization $f(u_1, u_2) = F(A(1, u_1, u_2)) \in \mathbb{C}[u_1, u_2]$. -/
noncomputable def projAffineChartPoly (A : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ))
    (F : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 2) ℂ :=
  TauCeti.dehomogenize 0 (MvPolynomial.linearSubst (LinearMap.toMatrix' A) F)

/-- Definitional unfolding of `projAffineChartPoly`. -/
theorem projAffineChartPoly_def (A : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) (F : MvPolynomial (Fin 3) ℂ) :
    projAffineChartPoly A F =
      TauCeti.dehomogenize 0 (MvPolynomial.linearSubst (LinearMap.toMatrix' A) F) := by rfl

/-- Evaluating `projAffineChartPoly A F` at `(u₀, u₁)` evaluates `F` at `A(1, u₀, u₁)`. -/
@[simp, grind =] theorem eval_projAffineChartPoly (A : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ))
    (F : MvPolynomial (Fin 3) ℂ) (u : Fin 2 → ℂ) :
    MvPolynomial.eval u (projAffineChartPoly A F) = MvPolynomial.eval (A ![1, u 0, u 1]) F := by
  rw [projAffineChartPoly_def, TauCeti.eval_dehomogenize, MvPolynomial.eval_linearSubst,
    LinearMap.toMatrix'_mulVec, show Fin.insertNth 0 (1 : ℂ) u = ![1, u 0, u 1] from by
      ext i; match i with | 0 => rfl | 1 => rfl | 2 => rfl]

/-- Standard blow-up chart pullback $(z_0, z_1) \mapsto F(A(1, z_0, z_0 z_1))$. -/
noncomputable def projBlowupChartPoly (A : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ))
    (F : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval (![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] :
    Fin 2 → MvPolynomial (Fin 2) ℂ) (projAffineChartPoly A F)

/-- Definitional unfolding of `projBlowupChartPoly`. -/
theorem projBlowupChartPoly_def (A : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) (F : MvPolynomial (Fin 3) ℂ) :
    projBlowupChartPoly A F =
      MvPolynomial.aeval (![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] :
        Fin 2 → MvPolynomial (Fin 2) ℂ) (projAffineChartPoly A F) := by rfl

/-- Evaluating `projBlowupChartPoly A F` at `(z₀, z₁)` evaluates `F` at `A(1, z₀, z₀ z₁)`. -/
@[simp, grind =] theorem eval_projBlowupChartPoly (A : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ))
    (F : MvPolynomial (Fin 3) ℂ) (z : Fin 2 → ℂ) :
    MvPolynomial.eval z (projBlowupChartPoly A F) =
      MvPolynomial.eval (A ![1, z 0, z 0 * z 1]) F := by
  rw [projBlowupChartPoly_def, ← MvPolynomial.aeval_eq_eval, MvPolynomial.comp_aeval_apply]
  have hev : (fun i : Fin 2 ↦ (MvPolynomial.aeval z)
      ((![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] :
        Fin 2 → MvPolynomial (Fin 2) ℂ) i)) = ![z 0, z 0 * z 1] := by ext i; fin_cases i <;> simp
  rw [hev, MvPolynomial.aeval_eq_eval, eval_projAffineChartPoly]; simp

private lemma coeff_blowupMap (f : MvPolynomial (Fin 2) ℂ) (t : Fin 2 →₀ ℕ) :
    (MvPolynomial.aeval (![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] :
        Fin 2 → MvPolynomial (Fin 2) ℂ) f).coeff t =
      if t 1 ≤ t 0 then f.coeff (Finsupp.equivFunOnFinite.symm ![t 0 - t 1, t 1]) else 0 := by
  have hmon : ∀ (s : Fin 2 →₀ ℕ) (c : ℂ),
      MvPolynomial.aeval (![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] :
        Fin 2 → MvPolynomial (Fin 2) ℂ) (MvPolynomial.monomial s c) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![s 0 + s 1, s 1]) c := fun s c ↦ by
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, ← mul_assoc]
    rw [mul_assoc (MvPolynomial.C c), ← pow_add, MvPolynomial.monomial_eq,
      Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]; simp [mul_assoc]
  conv_lhs => rw [f.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]; simp_rw [hmon, MvPolynomial.coeff_monomial]
  split_ifs with hle
  · rw [Finset.sum_eq_single (Finsupp.equivFunOnFinite.symm ![t 0 - t 1, t 1])]
    · have heq : Finsupp.equivFunOnFinite.symm ![t 0 - t 1 + t 1, t 1] = t := by
        ext i; fin_cases i <;> simp [Nat.sub_add_cancel hle]
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, heq, ↓reduceIte]
    · intro s _ hne; refine ite_eq_right_iff.mpr fun hst ↦ (hne ?_).elim
      have h0 : s 0 + s 1 = t 0 := by simpa using DFunLike.congr_fun hst 0
      have h1 : s 1 = t 1 := by simpa using DFunLike.congr_fun hst 1
      ext i; fin_cases i <;> simp <;> omega
    · intro hnot; simp [MvPolynomial.notMem_support_iff.mp hnot]
  · refine Finset.sum_eq_zero fun s _ ↦ ite_eq_right_iff.mpr fun hst ↦ ?_
    have h0 : s 0 + s 1 = t 0 := by simpa using DFunLike.congr_fun hst 0
    have h1 : s 1 = t 1 := by simpa using DFunLike.congr_fun hst 1
    omega

private lemma X_zero_pow_dvd_iff {g : MvPolynomial (Fin 2) ℂ} {m : ℕ} :
    MvPolynomial.X 0 ^ m ∣ g ↔ ∀ t : Fin 2 →₀ ℕ, t 0 < m → g.coeff t = 0 := by
  have hpow : (MvPolynomial.X 0 ^ m : MvPolynomial (Fin 2) ℂ) =
      MvPolynomial.monomial (Finsupp.single 0 m) 1 := MvPolynomial.X_pow_eq_monomial
  refine ⟨fun ⟨q, hq⟩ t ht ↦ ?_, fun h ↦ ⟨∑ t ∈ g.support,
      MvPolynomial.monomial (t - Finsupp.single 0 m) (g.coeff t), ?_⟩⟩
  · subst hq; rw [hpow, q.as_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
    refine ite_eq_right_iff.mpr fun hst ↦ ?_
    have h0 := DFunLike.congr_fun hst 0
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at h0; omega
  · conv_lhs => rw [g.as_sum]
    rw [hpow, Finset.mul_sum]; refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [MvPolynomial.monomial_mul_monomial, one_mul]
    have htm : m ≤ t 0 := by by_contra! hlt; exact MvPolynomial.mem_support_iff.mp ht (h t hlt)
    have hsub : Finsupp.single (0 : Fin 2) m + (t - Finsupp.single 0 m) = t := by
      ext i; fin_cases i <;> simp [Nat.add_sub_cancel' htm]
    rw [hsub]

/-- Multiplicity filtration by formal partial derivatives, affine Taylor vanishing, and blow-up
exceptional divisibility on $\mathbb{P}^2(\mathbb{C})$. -/
theorem hasProjMultiplicityAtLeast_iff_affine_or_blowup {F : MvPolynomial (Fin 3) ℂ} {d : ℕ}
    (hF : F.IsHomogeneous d) (A : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ))
    {p : ℙ ℂ (Fin 3 → ℂ)} (he0 : A ![1, 0, 0] ≠ 0)
    (hp : Projectivization.mk ℂ (A ![1, 0, 0]) he0 = p) (m : ℕ) :
    (HasProjMultiplicityAtLeast F p m ↔
      ∀ s : Fin 2 →₀ ℕ, s.degree < m → (projAffineChartPoly A.toLinearMap F).coeff s = 0) ∧
    (HasProjMultiplicityAtLeast F p m ↔
      MvPolynomial.X 0 ^ m ∣ projBlowupChartPoly A.toLinearMap F) := by
  have he0' : (![1, 0, 0] : Fin 3 → ℂ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  have hp_map : Projectivization.map A.toLinearMap A.injective
      (Projectivization.mk ℂ ![1, 0, 0] he0') = p := by simpa [Projectivization.map_mk] using hp
  set G := MvPolynomial.linearSubst (LinearMap.toMatrix' A.toLinearMap) F
  have hG : G.IsHomogeneous d := hF.linearSubst _
  have hmult_G : HasProjMultiplicityAtLeast F p m ↔ (m : ℕ∞) ≤ G.orderAt ![1, 0, 0] := by
    rw [← hp_map, ← hasProjMultiplicityAtLeast_linearSubst_iff,
      hasProjMultiplicityAtLeast_mk_iff_of_isHomogeneous hG, le_orderAt_iff_forall_foldr_pderiv]
  have haff_ord : (m : ℕ∞) ≤ G.orderAt ![1, 0, 0] ↔
      ∀ s : Fin 2 →₀ ℕ, s.degree < m → (TauCeti.dehomogenize 0 G).coeff s = 0 := by
    refine ⟨fun hord s hs ↦ ?_, fun hcoeff ↦ ?_⟩
    · let g : Fin 3 → MvPolynomial (Fin 2) ℂ := ![1, MvPolynomial.X 0, MvPolynomial.X 1]
      have h1 := MvPolynomial.orderAt_le_orderAt_aeval g (0 : Fin 2 → ℂ) G
      have hev : (fun i : Fin 3 ↦ MvPolynomial.eval (0 : Fin 2 → ℂ) (g i)) = ![1, 0, 0] := by
        ext i; fin_cases i <;> simp [g]
      have hdehom : TauCeti.dehomogenize (R := ℂ) 0 = MvPolynomial.aeval g :=
        MvPolynomial.algHom_ext fun i ↦ by
          match i with | 0 => simp [g] | 1 => simp [g] | 2 => simp [g]; rfl
      rw [hev, ← DFunLike.congr_fun hdehom G] at h1
      simpa [MvPolynomial.taylor_zero] using
        MvPolynomial.le_orderAt_iff.mp (hord.trans h1) s (by exact_mod_cast hs)
    · conv_rhs => rw [G.as_sum]
      refine Finset.sum_induction _ (fun q : MvPolynomial (Fin 3) ℂ ↦
          (m : ℕ∞) ≤ q.orderAt ![1, 0, 0])
        (fun a b ha hb ↦ (le_min ha hb).trans (MvPolynomial.min_orderAt_le_orderAt_add a b _))
        (by simp) fun t ht ↦ ?_
      have ht_deg : t.degree = d := by
        rw [Finsupp.degree_eq_weight_one]; exact hG (MvPolynomial.mem_support_iff.mp ht)
      let s : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm (t ∘ Fin.succAbove 0)
      have hcs := TauCeti.coeff_dehomogenize_of_isHomogeneous hG 0 ht_deg
      have hge : m ≤ t 1 + t 2 := by
        by_contra! hlt; exact MvPolynomial.mem_support_iff.mp ht (hcs ▸ hcoeff s (by
          rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]; simpa [s] using hlt))
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
      have hx1 : (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℂ).orderAt ![1, 0, 0] = 1 := by
        simpa using MvPolynomial.orderAt_X_sub_C (![1, 0, 0] : Fin 3 → ℂ) 1
      have hx2 : (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ).orderAt ![1, 0, 0] = 1 := by
        simpa using MvPolynomial.orderAt_X_sub_C (![1, 0, 0] : Fin 3 → ℂ) 2
      simp only [MvPolynomial.orderAt_mul, MvPolynomial.orderAt_pow, hx1, hx2, nsmul_one]
      calc (m : ℕ∞) ≤ ((t 1 + t 2 : ℕ) : ℕ∞) := by exact_mod_cast hge
        _ = 0 + (0 + (t 1 : ℕ∞) + (t 2 : ℕ∞)) := by simp [Nat.cast_add]
        _ ≤ _ := by gcongr <;> exact bot_le
  have h1 : HasProjMultiplicityAtLeast F p m ↔
      ∀ s : Fin 2 →₀ ℕ, s.degree < m → (projAffineChartPoly A.toLinearMap F).coeff s = 0 := by
    rw [projAffineChartPoly_def]; exact hmult_G.trans haff_ord
  refine ⟨h1, h1.trans ?_⟩
  rw [projBlowupChartPoly_def, X_zero_pow_dvd_iff]
  refine ⟨fun h t ht ↦ ?_, fun h s hs ↦ ?_⟩
  · rw [coeff_blowupMap]; split_ifs with hle
    · exact h _ (by rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]; simp [Nat.sub_add_cancel hle, ht])
    · rfl
  · have ht := h (Finsupp.equivFunOnFinite.symm ![s 0 + s 1, s 1])
      (by rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hs; simpa using hs)
    rw [coeff_blowupMap] at ht
    have hs_eq : Finsupp.equivFunOnFinite.symm ![s 0, s 1] = s := by ext i; fin_cases i <;> simp
    simpa [hs_eq] using ht

/-- Along $z_0 = 0$, the strict-transform quotient $H$ satisfying
`projBlowupChartPoly A F = X 0 ^ m * H` evaluates to $\sum_{j + k = m} c_{j, k} z_1^k$. -/
theorem aeval_zero_X_of_projBlowupChartPoly_eq_mul (A : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ))
    (F : MvPolynomial (Fin 3) ℂ) {m : ℕ} {H : MvPolynomial (Fin 2) ℂ}
    (hH : projBlowupChartPoly A F = MvPolynomial.X 0 ^ m * H) :
    MvPolynomial.aeval (![0, Polynomial.X] : Fin 2 → Polynomial ℂ) H =
      ∑ k ∈ Finset.range (m + 1),
        Polynomial.C
          ((projAffineChartPoly A F).coeff (Finsupp.equivFunOnFinite.symm ![m - k, k])) *
          Polynomial.X ^ k := by
  let f := projAffineChartPoly A F
  have hdeg : ∀ s ∈ f.support, m ≤ s 0 + s 1 := fun s hs ↦ by
    by_contra! hlt
    have ht0 := X_zero_pow_dvd_iff.mp ⟨H, hH⟩ (Finsupp.equivFunOnFinite.symm ![s 0 + s 1, s 1])
      (by simpa using hlt)
    rw [projBlowupChartPoly_def, coeff_blowupMap] at ht0
    have hs_eq : Finsupp.equivFunOnFinite.symm ![s 0, s 1] = s := by ext i; fin_cases i <;> simp
    exact MvPolynomial.mem_support_iff.mp hs (by simpa [f, hs_eq] using ht0)
  let H₀ : MvPolynomial (Fin 2) ℂ :=
    ∑ s ∈ f.support, MvPolynomial.C (f.coeff s) * MvPolynomial.X 0 ^ (s 0 + s 1 - m) *
      MvPolynomial.X 1 ^ s 1
  have hH₀ : projBlowupChartPoly A F = MvPolynomial.X 0 ^ m * H₀ := by
    rw [projBlowupChartPoly_def]; change MvPolynomial.aeval _ f = _; conv_lhs => rw [f.as_sum]
    rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
      Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
    have hpow : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ m *
        MvPolynomial.X 0 ^ (s 0 + s 1 - m) = MvPolynomial.X 0 ^ s 0 * MvPolynomial.X 0 ^ s 1 := by
      rw [← pow_add, ← pow_add, Nat.add_sub_cancel' (hdeg s hs)]
    linear_combination MvPolynomial.C (f.coeff s) * MvPolynomial.X 1 ^ s 1 * hpow.symm
  have hHeq : H = H₀ :=
    mul_left_cancel₀ (pow_ne_zero m (MvPolynomial.X_ne_zero 0)) (hH.symm.trans hH₀)
  subst hHeq; ext k
  simp only [H₀, map_sum, map_mul, map_pow, MvPolynomial.aeval_C, Polynomial.algebraMap_eq,
    MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Polynomial.lcoeff_apply, map_sum, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite,
    mul_one, mul_zero]
  by_cases hkm : k ≤ m
  · rw [Finset.sum_eq_single (a := k) (fun b _ hb ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hb)
      (fun hk ↦ (hk (Finset.mem_range.mpr (by omega))).elim)]
    simp only [↓reduceIte]
    let sk : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m - k, k]
    have hsk0 : sk 0 = m - k := by simp [sk]
    have hsk1 : sk 1 = k := by simp [sk]
    have hoff : ∀ s ∈ f.support, s ≠ sk →
        (Polynomial.C (f.coeff s) * 0 ^ (s 0 + s 1 - m) * Polynomial.X ^ s 1).coeff k = 0 := by
      intro s hs hne
      by_cases hs_sum : s 0 + s 1 = m
      · have hsk_ne : s 1 ≠ k := fun h1 ↦ hne (by ext i; fin_cases i <;> simp [sk] <;> omega)
        simp [hs_sum, hsk_ne.symm]
      · simp [zero_pow (by have := hdeg s hs; omega : s 0 + s 1 - m ≠ 0)]
    by_cases hsupp : sk ∈ f.support
    · rw [Finset.sum_eq_single sk hoff fun h ↦ (h hsupp).elim]
      simp [hsk0, hsk1, Nat.sub_add_cancel hkm, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        f, sk]
    · change _ = f.coeff sk
      rw [MvPolynomial.notMem_support_iff.mp hsupp]
      exact Finset.sum_eq_zero fun s hs ↦ hoff s hs fun h ↦ hsupp (h ▸ hs)
  · rw [Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun h ↦ by
      have := Finset.mem_range.mp hb; omega]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    by_cases hs_sum : s 0 + s 1 = m
    · simp only [hs_sum, Nat.sub_self, pow_zero, mul_one, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, mul_ite, mul_zero, ite_eq_right_iff]; rintro rfl; omega
    · simp [zero_pow (by have := hdeg s hs; omega : s 0 + s 1 - m ≠ 0)]

/-- When `projBlowupChartPoly A.toLinearMap F = X 0 ^ m * H`, the exceptional restriction
$H(0, z_1)$ vanishes identically iff $F$ has multiplicity at least $m + 1$ at $p$. -/
theorem aeval_zero_X_eq_zero_iff_hasProjMultiplicityAtLeast_succ
    {F : MvPolynomial (Fin 3) ℂ} {d : ℕ} (hF : F.IsHomogeneous d)
    (A : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) {p : ℙ ℂ (Fin 3 → ℂ)}
    (he0 : A ![1, 0, 0] ≠ 0) (hp : Projectivization.mk ℂ (A ![1, 0, 0]) he0 = p)
    {m : ℕ} {H : MvPolynomial (Fin 2) ℂ}
    (hH : projBlowupChartPoly A.toLinearMap F = MvPolynomial.X 0 ^ m * H) :
    MvPolynomial.aeval (![0, Polynomial.X] : Fin 2 → Polynomial ℂ) H = 0 ↔
      HasProjMultiplicityAtLeast F p (m + 1) := by
  have hm := (hasProjMultiplicityAtLeast_iff_affine_or_blowup hF A he0 hp m).2.mpr ⟨H, hH⟩
  have hcoeff_lt := (hasProjMultiplicityAtLeast_iff_affine_or_blowup hF A he0 hp m).1.mp hm
  rw [(hasProjMultiplicityAtLeast_iff_affine_or_blowup hF A he0 hp (m + 1)).1,
    aeval_zero_X_of_projBlowupChartPoly_eq_mul A.toLinearMap F hH]
  refine ⟨fun h0 s hs ↦ ?_, fun hsucc ↦ Finset.sum_eq_zero fun k hk ↦ ?_⟩
  · rcases lt_or_eq_of_le (Nat.le_of_lt_succ hs) with hlt | heq
    · exact hcoeff_lt s hlt
    · have hs1 : s 1 ≤ m := by rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at heq; omega
      have hs_eq : s = Finsupp.equivFunOnFinite.symm ![m - s 1, s 1] := by
        rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at heq
        ext i; match i with | 0 => simp; omega | 1 => simp
      have hc := congrArg (Polynomial.lcoeff ℂ (s 1)) h0
      rw [map_zero, map_sum, Finset.sum_eq_single (s 1) (fun b _ hb ↦ by simp [hb.symm])
        (fun hnot ↦ (hnot (Finset.mem_range.mpr (by omega))).elim), Polynomial.lcoeff_apply,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        mul_one] at hc
      rwa [hs_eq]
  · have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    let sk : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m - k, k]
    have hdeg : sk.degree < m + 1 := by
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]; simp [sk]; omega
    change Polynomial.C ((projAffineChartPoly A.toLinearMap F).coeff sk) * _ = 0
    rw [hsucc sk hdeg, map_zero, zero_mul]

end MultiplicityFiltration

section GeneralPositionDef

/-- Del Pezzo general position for $p : \mathrm{Fin}\,r \to \mathbb{P}^2(\mathbb{C})$:
injectivity, no three collinear, no six on a conic, and no eight on a cubic singular at one. -/
def IsInDelPezzoGeneralPosition {r : ℕ} (pts : Fin r → ℙ ℂ (Fin 3 → ℂ)) : Prop :=
  Function.Injective pts ∧
  (∀ ι : Fin 3 ↪ Fin r, ∀ L : MvPolynomial (Fin 3) ℂ, L.IsHomogeneous 1 →
    (∀ k : Fin 3, MvPolynomial.eval (pts (ι k)).rep L = 0) → L = 0) ∧
  (∀ ι : Fin 6 ↪ Fin r, ∀ Q : MvPolynomial (Fin 3) ℂ, Q.IsHomogeneous 2 →
    (∀ k : Fin 6, MvPolynomial.eval (pts (ι k)).rep Q = 0) → Q = 0) ∧
  (∀ ι : Fin 8 ↪ Fin r, ∀ F : MvPolynomial (Fin 3) ℂ, F.IsHomogeneous 3 →
    (∀ k : Fin 8, MvPolynomial.eval (pts (ι k)).rep F = 0) →
    (∀ j : Fin 3, MvPolynomial.eval (pts (ι 0)).rep (MvPolynomial.pderiv j F) = 0) → F = 0)

/-- Definitional unfolding of `IsInDelPezzoGeneralPosition`. -/
theorem isInDelPezzoGeneralPosition_def {r : ℕ} (pts : Fin r → ℙ ℂ (Fin 3 → ℂ)) :
    IsInDelPezzoGeneralPosition pts = (Function.Injective pts ∧
      (∀ ι : Fin 3 ↪ Fin r, ∀ L : MvPolynomial (Fin 3) ℂ, L.IsHomogeneous 1 →
        (∀ k : Fin 3, MvPolynomial.eval (pts (ι k)).rep L = 0) → L = 0) ∧
      (∀ ι : Fin 6 ↪ Fin r, ∀ Q : MvPolynomial (Fin 3) ℂ, Q.IsHomogeneous 2 →
        (∀ k : Fin 6, MvPolynomial.eval (pts (ι k)).rep Q = 0) → Q = 0) ∧
      (∀ ι : Fin 8 ↪ Fin r, ∀ F : MvPolynomial (Fin 3) ℂ, F.IsHomogeneous 3 →
        (∀ k : Fin 8, MvPolynomial.eval (pts (ι k)).rep F = 0) →
        (∀ j : Fin 3, MvPolynomial.eval (pts (ι 0)).rep (MvPolynomial.pderiv j F) = 0) →
        F = 0)) := by rfl

/-- Biconditional characterization of `IsInDelPezzoGeneralPosition`. -/
@[grind =] theorem isInDelPezzoGeneralPosition_iff {r : ℕ} {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)} :
    IsInDelPezzoGeneralPosition pts ↔ Function.Injective pts ∧
      (∀ ι : Fin 3 ↪ Fin r, ∀ L : MvPolynomial (Fin 3) ℂ, L.IsHomogeneous 1 →
        (∀ k : Fin 3, MvPolynomial.eval (pts (ι k)).rep L = 0) → L = 0) ∧
      (∀ ι : Fin 6 ↪ Fin r, ∀ Q : MvPolynomial (Fin 3) ℂ, Q.IsHomogeneous 2 →
        (∀ k : Fin 6, MvPolynomial.eval (pts (ι k)).rep Q = 0) → Q = 0) ∧
      (∀ ι : Fin 8 ↪ Fin r, ∀ F : MvPolynomial (Fin 3) ℂ, F.IsHomogeneous 3 →
        (∀ k : Fin 8, MvPolynomial.eval (pts (ι k)).rep F = 0) →
        (∀ j : Fin 3, MvPolynomial.eval (pts (ι 0)).rep (MvPolynomial.pderiv j F) = 0) →
        F = 0) := by rfl

/-- Pairwise distinctness of a configuration in del Pezzo general position. -/
theorem IsInDelPezzoGeneralPosition.injective {r : ℕ} {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)}
    (h : IsInDelPezzoGeneralPosition pts) : Function.Injective pts := h.1

/-- Bundled injection `Fin r ↪ ℙ ℂ (Fin 3 → ℂ)` associated with `IsInDelPezzoGeneralPosition`. -/
def IsInDelPezzoGeneralPosition.toEmbedding {r : ℕ} {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)}
    (h : IsInDelPezzoGeneralPosition pts) : Fin r ↪ ℙ ℂ (Fin 3 → ℂ) := ⟨pts, h.injective⟩

/-- Evaluation of `IsInDelPezzoGeneralPosition.toEmbedding` applies `pts`. -/
@[simp, grind =] theorem IsInDelPezzoGeneralPosition.toEmbedding_apply {r : ℕ}
    {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)} (h : IsInDelPezzoGeneralPosition pts) (i : Fin r) :
    h.toEmbedding i = pts i := by rfl

/-- No three distinct points of `pts` lie on a projective line. -/
theorem IsInDelPezzoGeneralPosition.no_three_collinear {r : ℕ} {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)}
    (h : IsInDelPezzoGeneralPosition pts) (ι : Fin 3 ↪ Fin r) (L : MvPolynomial (Fin 3) ℂ)
    (hL : L.IsHomogeneous 1) (hvan : ∀ k : Fin 3, MvPolynomial.eval (pts (ι k)).rep L = 0) :
    L = 0 := h.2.1 ι L hL hvan

/-- No six distinct points of `pts` lie on a plane conic. -/
theorem IsInDelPezzoGeneralPosition.no_six_on_conic {r : ℕ} {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)}
    (h : IsInDelPezzoGeneralPosition pts) (ι : Fin 6 ↪ Fin r) (Q : MvPolynomial (Fin 3) ℂ)
    (hQ : Q.IsHomogeneous 2) (hvan : ∀ k : Fin 6, MvPolynomial.eval (pts (ι k)).rep Q = 0) :
    Q = 0 := h.2.2.1 ι Q hQ hvan

/-- No eight distinct points of `pts` lie on a plane cubic singular at one of them. -/
theorem IsInDelPezzoGeneralPosition.no_eight_singular_cubic {r : ℕ}
    {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)} (h : IsInDelPezzoGeneralPosition pts) (ι : Fin 8 ↪ Fin r)
    (F : MvPolynomial (Fin 3) ℂ) (hF : F.IsHomogeneous 3)
    (hvan : ∀ k : Fin 8, MvPolynomial.eval (pts (ι k)).rep F = 0)
    (hsing : ∀ j : Fin 3, MvPolynomial.eval (pts (ι 0)).rep (MvPolynomial.pderiv j F) = 0) :
    F = 0 := h.2.2.2 ι F hF hvan hsing

private lemma det_ne_zero_iff_linearIndependent (v : Fin 3 → Fin 3 → ℂ) :
    Matrix.det v ≠ 0 ↔ LinearIndependent ℂ v := by
  refine ⟨Matrix.linearIndependent_rows_of_det_ne_zero, fun hli ↦ ?_⟩
  let b : Module.Basis (Fin 3) ℂ (Fin 3 → ℂ) :=
    Module.Basis.mk hli (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hli, Module.finrank_fin_fun, Fintype.card_fin])).ge
  let N : Matrix (Fin 3) (Fin 3) ℂ := fun i j ↦ b.repr (Pi.single i 1) j
  have hmul : N * Matrix.of v = 1 := by
    ext i k; rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum := congrFun (b.sum_repr (Pi.single i (1 : ℂ))) k
    simpa [N, b, Module.Basis.mk_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, Matrix.of_apply, eq_comm] using hsum
  exact (Matrix.isUnit_det_of_left_inverse hmul).ne_zero

/-- Three vectors $v_0, v_1, v_2 \in \mathbb{C}^3$ admit no nonzero vanishing homogeneous linear
form iff $\det(v_0, v_1, v_2) \ne 0$. -/
theorem forall_isHomogeneous_one_eq_zero_iff_det_ne_zero (v : Fin 3 → Fin 3 → ℂ) :
    (∀ L : MvPolynomial (Fin 3) ℂ, L.IsHomogeneous 1 →
      (∀ k : Fin 3, MvPolynomial.eval (v k) L = 0) → L = 0) ↔ Matrix.det v ≠ 0 := by
  refine ⟨fun h hdet ↦ ?_, fun hdet L hL hvan ↦ ?_⟩
  · let Vt : Fin 3 → Fin 3 → ℂ := fun j k ↦ v k j
    have hdep : ¬ LinearIndependent ℂ Vt := fun hli ↦
      (det_ne_zero_iff_linearIndependent Vt).mpr hli (by
        have htr : Matrix.det Vt = (Matrix.transpose (Matrix.of v)).det := rfl
        rw [htr, Matrix.det_transpose]; exact hdet)
    obtain ⟨c, hc_sum, j₀, hcj₀⟩ := Fintype.not_linearIndependent_iff.mp hdep
    let L : MvPolynomial (Fin 3) ℂ := ∑ j : Fin 3, MvPolynomial.C (c j) * MvPolynomial.X j
    have hL1 : L.IsHomogeneous 1 :=
      MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ MvPolynomial.isHomogeneous_C_mul_X (c j) j
    have hL0 := h L hL1 fun k ↦ by simpa [L, Vt, map_sum, mul_comm] using congrFun hc_sum k
    have hc0 : L.coeff (Finsupp.single j₀ 1) = 0 := by rw [hL0]; simp
    simp only [L, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      Finsupp.single_left_inj one_ne_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at hc0
    exact hcj₀ hc0
  · have hL_eq : L = ∑ j : Fin 3, L.coeff (Finsupp.single j 1) • MvPolynomial.X j := by
      conv_lhs => rw [← MvPolynomial.homogeneousComponent_eq_self hL,
        MvPolynomial.homogeneousComponent_one_eq_sum]
    have hmul : Matrix.of v *ᵥ (fun j : Fin 3 ↦ L.coeff (Finsupp.single j 1)) = 0 := by
      ext k; have hk := hvan k; rw [hL_eq, map_sum] at hk
      simpa [Matrix.mulVec, dotProduct, mul_comm] using hk
    have hc0 := Matrix.eq_zero_of_mulVec_eq_zero (show (Matrix.of v).det ≠ 0 from hdet) hmul
    rw [hL_eq]; exact Finset.sum_eq_zero fun j _ ↦ by simp [congrFun hc0 j]

/-- Three vectors in $\mathbb{C}^3$ have no nonzero vanishing linear form iff independent. -/
theorem forall_isHomogeneous_one_eq_zero_iff_linearIndependent (v : Fin 3 → Fin 3 → ℂ) :
    (∀ L : MvPolynomial (Fin 3) ℂ, L.IsHomogeneous 1 →
      (∀ k : Fin 3, MvPolynomial.eval (v k) L = 0) → L = 0) ↔ LinearIndependent ℂ v :=
  (forall_isHomogeneous_one_eq_zero_iff_det_ne_zero v).trans (det_ne_zero_iff_linearIndependent v)

/-- Any three distinct points of `pts` have linearly independent representatives. -/
theorem IsInDelPezzoGeneralPosition.linearIndependent_three {r : ℕ}
    {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)} (h : IsInDelPezzoGeneralPosition pts) (ι : Fin 3 ↪ Fin r) :
    LinearIndependent ℂ (fun k : Fin 3 ↦ (pts (ι k)).rep) :=
  (forall_isHomogeneous_one_eq_zero_iff_linearIndependent _).mp (h.no_three_collinear ι)

/-- Any three distinct points of `pts` have nonzero $3 \times 3$ representative determinant. -/
theorem IsInDelPezzoGeneralPosition.det_ne_zero_three {r : ℕ}
    {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)} (h : IsInDelPezzoGeneralPosition pts) (ι : Fin 3 ↪ Fin r) :
    Matrix.det (fun k : Fin 3 ↦ (pts (ι k)).rep) ≠ 0 :=
  (forall_isHomogeneous_one_eq_zero_iff_det_ne_zero _).mp (h.no_three_collinear ι)

end GeneralPositionDef

section NoEffectiveRoots

/-- Characterization of del Pezzo general position ($0 \le r \le 8$) by non-existence of effective
ADE $(-2)$-roots in $\Phi(r)$. -/
theorem isInDelPezzoGeneralPosition_iff_no_effective_root {r : ℕ} (hr : r ≤ 8)
    {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)} (hinj : Function.Injective pts) :
    IsInDelPezzoGeneralPosition pts ↔
      ∀ α : ℤ × (Fin r → ℤ), IsDelPezzoRoot r α → 1 ≤ α.1 →
        ∀ F : MvPolynomial (Fin 3) ℂ, F.IsHomogeneous α.1.toNat →
          (∀ i : Fin r, HasProjMultiplicityAtLeast F (pts i) (-α.2 i).toNat) → F = 0 := by
  refine ⟨fun hgp α hα hd1 F hF hmult ↦ ?_, fun hroot ↦ ⟨hinj, ?_, ?_, ?_⟩⟩
  · have hmem := (mem_delPezzoRootFinset_iff hr).mpr hα
    rw [delPezzoRootFinset_def] at hmem; simp only [Finset.mem_union] at hmem
    rcases hmem with ((((((hm3 | hm2) | hm1) | h0) | hp1) | hp2) | hp3)
    · rcases Finset.mem_biUnion.mp hm3 with ⟨_, _, hj⟩
      rcases Finset.mem_image.mp hj with ⟨_, _, rfl⟩; omega
    · rcases Finset.mem_image.mp hm2 with ⟨_, _, rfl⟩; omega
    · rcases Finset.mem_image.mp hm1 with ⟨_, _, rfl⟩; omega
    · rcases Finset.mem_biUnion.mp h0 with ⟨_, _, hj⟩
      rcases Finset.mem_image.mp hj with ⟨_, _, rfl⟩; omega
    · rcases Finset.mem_image.mp hp1 with ⟨s, hs, rfl⟩
      let e : Fin 3 ≃ s := (s.equivFin.trans (finCongr (Finset.mem_powersetCard.mp hs).2)).symm
      let ι : Fin 3 ↪ Fin r := e.toEmbedding.trans (Function.Embedding.subtype _)
      refine hgp.no_three_collinear ι F (by simpa using hF) fun k ↦ ?_
      have hmem_k : ι k ∈ s := (e k).2
      have hm_k := hmult (ι k)
      simpa [zero_add, hmem_k, projPolyVanishes_iff_eval_rep (by simpa using hF)] using hm_k
    · rcases Finset.mem_image.mp hp2 with ⟨s, hs, rfl⟩
      let e : Fin 6 ≃ s := (s.equivFin.trans (finCongr (Finset.mem_powersetCard.mp hs).2)).symm
      let ι : Fin 6 ↪ Fin r := e.toEmbedding.trans (Function.Embedding.subtype _)
      refine hgp.no_six_on_conic ι F (by simpa using hF) fun k ↦ ?_
      have hmem_k : ι k ∈ s := (e k).2
      have hm_k := hmult (ι k)
      simpa [zero_add, hmem_k, projPolyVanishes_iff_eval_rep (by simpa using hF)] using hm_k
    · rcases Finset.mem_biUnion.mp hp3 with ⟨s, hs, hj⟩
      rcases Finset.mem_image.mp hj with ⟨j, hjs, rfl⟩
      have her_card : (s.erase j).card = 7 := by
        rw [Finset.card_erase_of_mem hjs, (Finset.mem_powersetCard.mp hs).2]
      let e7 : Fin 7 ≃ (s.erase j) := ((s.erase j).equivFin.trans (finCongr her_card)).symm
      let ι : Fin 8 ↪ Fin r := ⟨Fin.cons j (fun k ↦ (e7 k).1), fun a b hab ↦ by
        cases a using Fin.cases with
        | zero => cases b using Fin.cases with
          | zero => rfl | succ b' => exact ((Finset.mem_erase.mp (e7 b').2).1 hab.symm).elim
        | succ a' => cases b using Fin.cases with
          | zero => exact ((Finset.mem_erase.mp (e7 a').2).1 hab).elim
          | succ b' => exact congrArg Fin.succ (e7.injective (Subtype.ext hab))⟩
      have hF3 : F.IsHomogeneous 3 := by simpa using hF
      have h0_mult := hmult (ι 0)
      have hι0 : ι 0 = j := rfl
      simp only [hι0, hjs, ↓reduceIte] at h0_mult
      change HasProjMultiplicityAtLeast F (pts j) 2 at h0_mult
      rw [hasProjMultiplicityAtLeast_two_iff_of_isHomogeneous hF3] at h0_mult
      refine hgp.no_eight_singular_cubic ι F hF3 (fun k ↦ ?_) h0_mult.2
      cases k using Fin.cases with
      | zero => exact h0_mult.1
      | succ k' =>
        have hk_er : ι k'.succ ∈ s.erase j := (e7 k').2
        have hm_k := hmult (ι k'.succ)
        simpa [Finset.mem_of_mem_erase hk_er, (Finset.mem_erase.mp hk_er).1,
          projPolyVanishes_iff_eval_rep hF3] using hm_k
  · intro ι L hL hvan
    let s : Finset (Fin r) := Finset.univ.map ι
    let α : ℤ × (Fin r → ℤ) := (1, fun i ↦ 0 + if i ∈ s then -1 else 0)
    have hα : α ∈ delPezzoRootFinset r := by
      rw [delPezzoRootFinset_def]; simp only [Finset.mem_union]; left; left; right
      exact Finset.mem_image.mpr ⟨s,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, by simp [s]⟩, rfl⟩
    refine hroot α ((mem_delPezzoRootFinset_iff hr).mp hα) le_rfl L hL fun i ↦ ?_
    by_cases his : i ∈ s
    · obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp his
      simpa [α, his, projPolyVanishes_iff_eval_rep hL] using hvan k
    · simp [α, his]
  · intro ι Q hQ hvan
    let s : Finset (Fin r) := Finset.univ.map ι
    let α : ℤ × (Fin r → ℤ) := (2, fun i ↦ 0 + if i ∈ s then -1 else 0)
    have hα : α ∈ delPezzoRootFinset r := by
      rw [delPezzoRootFinset_def]; simp only [Finset.mem_union]; left; right
      exact Finset.mem_image.mpr ⟨s,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, by simp [s]⟩, rfl⟩
    refine hroot α ((mem_delPezzoRootFinset_iff hr).mp hα) (by simp [α]) Q hQ fun i ↦ ?_
    by_cases his : i ∈ s
    · obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp his
      simpa [α, his, projPolyVanishes_iff_eval_rep hQ] using hvan k
    · simp [α, his]
  · intro ι F hF hvan hsing
    let s : Finset (Fin r) := Finset.univ.map ι
    have h0s : ι 0 ∈ s := Finset.mem_map.mpr ⟨0, Finset.mem_univ 0, rfl⟩
    let α : ℤ × (Fin r → ℤ) := (3, fun i ↦ (if i ∈ s then -1 else 0) + if i = ι 0 then -1 else 0)
    have hα : α ∈ delPezzoRootFinset r := by
      rw [delPezzoRootFinset_def]; simp only [Finset.mem_union]; right
      exact Finset.mem_biUnion.mpr
        ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, by simp [s]⟩,
          Finset.mem_image.mpr ⟨ι 0, h0s, rfl⟩⟩
    refine hroot α ((mem_delPezzoRootFinset_iff hr).mp hα) (by simp [α]) F hF fun i ↦ ?_
    by_cases hi0 : i = ι 0
    · subst hi0; simp only [α, h0s, ↓reduceIte]; change HasProjMultiplicityAtLeast F (pts (ι 0)) 2
      exact (hasProjMultiplicityAtLeast_two_iff_of_isHomogeneous hF _).mpr ⟨hvan 0, hsing⟩
    · by_cases his : i ∈ s
      · obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp his
        simpa [α, his, hi0, projPolyVanishes_iff_eval_rep hF] using hvan k
      · simp [α, his, hi0]

end NoEffectiveRoots

section SymmetryAndNormalization

/-- Del Pezzo general position pulls back along any embedding $\mathrm{Fin}\,r' \hookrightarrow
\mathrm{Fin}\,r$. -/
theorem IsInDelPezzoGeneralPosition.comp_embedding {r' r : ℕ}
    {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)} (h : IsInDelPezzoGeneralPosition pts)
    (e : Fin r' ↪ Fin r) : IsInDelPezzoGeneralPosition (pts ∘ e) :=
  ⟨h.injective.comp e.injective,
    fun ι L hL hvan ↦ h.no_three_collinear (ι.trans e) L hL hvan,
    fun ι Q hQ hvan ↦ h.no_six_on_conic (ι.trans e) Q hQ hvan,
    fun ι F hF hvan hsing ↦ h.no_eight_singular_cubic (ι.trans e) F hF hvan hsing⟩

/-- Reindexing by $\sigma \in \mathfrak{S}_r$ preserves `IsInDelPezzoGeneralPosition`. -/
@[simp, grind =] theorem isInDelPezzoGeneralPosition_comp_perm_iff {r : ℕ}
    (σ : Equiv.Perm (Fin r)) {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)} :
    IsInDelPezzoGeneralPosition (pts ∘ σ) ↔ IsInDelPezzoGeneralPosition pts := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_embedding σ.toEmbedding⟩
  convert h.comp_embedding σ.symm.toEmbedding using 1; ext i; simp

/-- Postcomposition with $A \in \mathrm{GL}_3(\mathbb{C})$ preserves del Pezzo general position. -/
theorem IsInDelPezzoGeneralPosition.map_linearEquiv {r : ℕ}
    {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)} (h : IsInDelPezzoGeneralPosition pts)
    (A : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) :
    IsInDelPezzoGeneralPosition (Projectivization.map A.toLinearMap A.injective ∘ pts) := by
  have hlin_inj : ∀ {G : MvPolynomial (Fin 3) ℂ},
      MvPolynomial.linearSubst (LinearMap.toMatrix' A.toLinearMap) G = 0 → G = 0 := fun hG0 ↦ by
    have := congrArg (MvPolynomial.linearSubst (LinearMap.toMatrix' A.symm.toLinearMap)) hG0
    simpa [← MvPolynomial.linearSubst_mul_apply, ← LinearMap.toMatrix'_comp, A.comp_symm] using this
  refine ⟨(Projectivization.map_injective A.toLinearMap A.injective).comp h.injective, ?_, ?_, ?_⟩
  · intro ι L hL hvan; refine hlin_inj (h.no_three_collinear ι _ (hL.linearSubst _) fun k ↦ ?_)
    rw [← projPolyVanishes_iff_eval_rep (hL.linearSubst _), projPolyVanishes_linearSubst_iff,
      projPolyVanishes_iff_eval_rep hL]; exact hvan k
  · intro ι Q hQ hvan; refine hlin_inj (h.no_six_on_conic ι _ (hQ.linearSubst _) fun k ↦ ?_)
    rw [← projPolyVanishes_iff_eval_rep (hQ.linearSubst _), projPolyVanishes_linearSubst_iff,
      projPolyVanishes_iff_eval_rep hQ]; exact hvan k
  · intro ι F hF hvan hsing
    have h0 : HasProjMultiplicityAtLeast F
        (Projectivization.map A.toLinearMap A.injective (pts (ι 0))) 2 :=
      (hasProjMultiplicityAtLeast_two_iff_of_isHomogeneous hF _).mpr ⟨hvan 0, hsing⟩
    rw [← hasProjMultiplicityAtLeast_linearSubst_iff] at h0
    obtain ⟨_, hgrad⟩ :=
      (hasProjMultiplicityAtLeast_two_iff_of_isHomogeneous (hF.linearSubst _) _).mp h0
    refine hlin_inj (h.no_eight_singular_cubic ι _ (hF.linearSubst _) (fun k ↦ ?_) hgrad)
    rw [← projPolyVanishes_iff_eval_rep (hF.linearSubst _), projPolyVanishes_linearSubst_iff,
      projPolyVanishes_iff_eval_rep hF]; exact hvan k

/-- Biconditional invariance of `IsInDelPezzoGeneralPosition` under $\mathrm{GL}_3(\mathbb{C})$. -/
@[simp, grind =] theorem isInDelPezzoGeneralPosition_map_linearEquiv_iff {r : ℕ}
    (A : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ)) {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)} :
    IsInDelPezzoGeneralPosition (Projectivization.map A.toLinearMap A.injective ∘ pts) ↔
      IsInDelPezzoGeneralPosition pts := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_linearEquiv A⟩
  convert h.map_linearEquiv A.symm using 1; ext i; simp only [Function.comp_apply]
  induction pts i using Projectivization.ind with | h v hv => simp [Projectivization.map_mk]

/-- Invariance of `IsInDelPezzoGeneralPosition` under $g \in \mathrm{PGL}_3(\mathbb{C})$. -/
@[simp, grind =] theorem isInDelPezzoGeneralPosition_pgl_smul_iff {r : ℕ}
    (g : PGL(3, ℂ)) {pts : Fin r → ℙ ℂ (Fin 3 → ℂ)} :
    IsInDelPezzoGeneralPosition ((g • ·) ∘ pts) ↔ IsInDelPezzoGeneralPosition pts := by
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk M =>
  let A : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) := (Matrix.GeneralLinearGroup.toLin M).toLinearEquiv
  have hsmul : ((Matrix.ProjGenLinGroup.mk M : PGL(3, ℂ)) • ·) ∘ pts =
      Projectivization.map A.toLinearMap A.injective ∘ pts := by
    ext i; simp only [Function.comp_apply]
    induction pts i using Projectivization.ind with | h v hv =>
      rw [Projectivization.PGL.mk_smul_mk, Projectivization.map_mk]; rfl
  rw [hsmul, isInDelPezzoGeneralPosition_map_linearEquiv_iff]

/-- Representative vectors $(1,0,0), (0,1,0), (0,0,1), (1,1,1)$ of `stdFourPoints`. -/
def stdFourPointsVec : Fin 4 → Fin 3 → ℂ
  | 0 => ![1, 0, 0] | 1 => ![0, 1, 0] | 2 => ![0, 0, 1] | 3 => ![1, 1, 1]

/-- Definitional unfolding of `stdFourPointsVec`. -/
theorem stdFourPointsVec_def (i : Fin 4) :
    stdFourPointsVec i = match i with
      | 0 => ![1, 0, 0] | 1 => ![0, 1, 0] | 2 => ![0, 0, 1] | 3 => ![1, 1, 1] := by rfl

/-- Every vector of `stdFourPointsVec` is nonzero. -/
theorem stdFourPointsVec_ne_zero (i : Fin 4) : stdFourPointsVec i ≠ 0 := by
  fin_cases i <;> intro h <;> first
    | (simpa [stdFourPointsVec] using congrFun h 0)
    | (simpa [stdFourPointsVec] using congrFun h 1)
    | (simpa [stdFourPointsVec] using congrFun h 2)

/-- The standard four-point projective frame $[1:0:0], [0:1:0], [0:0:1], [1:1:1]$. -/
noncomputable def stdFourPoints (i : Fin 4) : ℙ ℂ (Fin 3 → ℂ) :=
  Projectivization.mk ℂ (stdFourPointsVec i) (stdFourPointsVec_ne_zero i)

/-- Definitional unfolding of `stdFourPoints`. -/
theorem stdFourPoints_def (i : Fin 4) :
    stdFourPoints i =
      Projectivization.mk ℂ (stdFourPointsVec i) (stdFourPointsVec_ne_zero i) := by rfl

private lemma stdFourPointsVec_castSucc (k : Fin 3) :
    stdFourPointsVec k.castSucc = Pi.single k 1 := by
  fin_cases k <;> (ext j; fin_cases j <;> simp [stdFourPointsVec])

/-- Four-point projective normalization: for any four points in del Pezzo general position, there
exists $A \in \mathrm{GL}_3(\mathbb{C})$, unique up to nonzero scalar, mapping `stdFourPoints i` to
`pts i` for all $i \in \mathrm{Fin}\,4$. -/
theorem exists_linearEquiv_comp_stdFourPoints {pts : Fin 4 → ℙ ℂ (Fin 3 → ℂ)}
    (h : IsInDelPezzoGeneralPosition pts) :
    ∃ A : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ),
      (∀ i : Fin 4,
        Projectivization.map A.toLinearMap A.injective (stdFourPoints i) = pts i) ∧
      ∀ B : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ),
        (∀ i : Fin 4,
          Projectivization.map B.toLinearMap B.injective (stdFourPoints i) = pts i) →
        ∃ c : ℂˣ, B.toLinearMap = (c : ℂ) • A.toLinearMap := by
  have hli₀ := h.linearIndependent_three ⟨Fin.castSucc, Fin.castSucc_injective 3⟩
  let b : Module.Basis (Fin 3) ℂ (Fin 3 → ℂ) :=
    Module.Basis.mk hli₀ (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hli₀, Module.finrank_fin_fun, Fintype.card_fin])).ge
  let c : Fin 3 → ℂ := b.repr (pts 3).rep
  have hc_sum : ∑ k : Fin 3, c k • (pts k.castSucc).rep = (pts 3).rep := by
    simpa [b, c] using b.sum_repr (pts 3).rep
  have hc_ne : ∀ k : Fin 3, c k ≠ 0 := fun k hck ↦ by
    let ι_k : Fin 3 ↪ Fin 4 := ⟨fun j ↦ if j = k then 3 else j.castSucc, fun x y hxy ↦ by
      by_cases hx : x = k <;> by_cases hy : y = k
      · exact hx.trans hy.symm
      · simp only [hx, hy, ↓reduceIte] at hxy; exact (Fin.castSucc_ne_last y hxy.symm).elim
      · simp only [hx, hy, ↓reduceIte] at hxy; exact (Fin.castSucc_ne_last x hxy).elim
      · simp only [hx, hy, ↓reduceIte] at hxy; exact Fin.castSucc_injective 3 hxy⟩
    have hli_k := Fintype.linearIndependent_iff.mp (h.linearIndependent_three ι_k)
    let g : Fin 3 → ℂ := fun j ↦ if j = k then 1 else -c j
    have hg0 : ∑ j : Fin 3, g j • (pts (ι_k j)).rep = (0 : Fin 3 → ℂ) := by
      have hsplit : (∑ j : Fin 3, g j • (pts (ι_k j)).rep) =
          (pts 3).rep - ∑ j : Fin 3, c j • (pts j.castSucc).rep := by
        rw [← Finset.sum_erase_add Finset.univ (fun j ↦ g j • (pts (ι_k j)).rep)
            (Finset.mem_univ k),
          ← Finset.sum_erase_add Finset.univ (fun j ↦ c j • (pts j.castSucc).rep)
            (Finset.mem_univ k)]
        have hιk : ι_k k = 3 := ite_eq_left rfl
        simp only [g, ↓reduceIte, one_smul, hιk, hck, zero_smul, add_zero]
        rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        refine congrArg ((pts 3).rep + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
        have hjk : j ≠ k := Finset.ne_of_mem_erase hj
        have hιj : ι_k j = j.castSucc := ite_eq_right hjk
        rw [ite_eq_right hjk, hιj, neg_smul]
      rw [hsplit, hc_sum, sub_self]
    have hgk := hli_k g hg0 k; simp [g] at hgk
  let b' : Module.Basis (Fin 3) ℂ (Fin 3 → ℂ) := b.unitsSMul fun k ↦ Units.mk0 (c k) (hc_ne k)
  let A : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) := (Pi.basisFun ℂ (Fin 3)).equiv b' (Equiv.refl _)
  have hA_single : ∀ k : Fin 3, A (Pi.single k 1) = c k • (pts k.castSucc).rep := fun k ↦ by
    rw [← Pi.basisFun_apply ℂ (Fin 3) k, (Pi.basisFun ℂ (Fin 3)).equiv_apply]
    simp only [b', b, Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0,
      Module.Basis.mk_apply]; rfl
  have hvec3 : stdFourPointsVec 3 = ∑ k : Fin 3, Pi.single k 1 := by
    ext j; fin_cases j <;> simp [stdFourPointsVec]
  have hA_map : ∀ i : Fin 4,
      Projectivization.map A.toLinearMap A.injective (stdFourPoints i) = pts i := fun i ↦ by
    rw [stdFourPoints_def, Projectivization.map_mk, ← (pts i).mk_rep, Projectivization.mk_eq_mk_iff]
    refine Fin.lastCases ⟨1, ?_⟩ (fun k ↦ ⟨Units.mk0 (c k) (hc_ne k), ?_⟩) i
    · rw [one_smul]; change (pts 3).rep = A (stdFourPointsVec 3)
      rw [hvec3, map_sum]; simpa [hA_single] using hc_sum.symm
    · simpa [stdFourPointsVec_castSucc k, Units.smul_def] using (hA_single k).symm
  refine ⟨A, hA_map, fun B hB ↦ ?_⟩
  let D : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) := B.trans A.symm
  have hD_fix : ∀ i : Fin 4,
      Projectivization.map D.toLinearMap D.injective (stdFourPoints i) = stdFourPoints i := by
    intro i; have hBi := hB i; rw [← hA_map i] at hBi
    simpa [Projectivization.map_mk, stdFourPoints_def, D] using
      congrArg (Projectivization.map A.symm.toLinearMap A.symm.injective) hBi
  have hD_single : ∀ k : Fin 3, ∃ u : ℂˣ, D (Pi.single k 1) = (u : ℂ) • Pi.single k 1 := fun k ↦ by
    have hk := hD_fix k.castSucc
    rw [stdFourPoints_def, Projectivization.map_mk, Projectivization.mk_eq_mk_iff] at hk
    obtain ⟨u, hu⟩ := hk
    exact ⟨u, by simpa [stdFourPointsVec_castSucc k, Units.smul_def] using hu.symm⟩
  choose u hu using hD_single
  have hD3 := hD_fix 3
  rw [stdFourPoints_def, Projectivization.map_mk, Projectivization.mk_eq_mk_iff] at hD3
  obtain ⟨u3, hu3⟩ := hD3; rw [hvec3, map_sum] at hu3
  have hu_eq : ∀ k : Fin 3, (u k : ℂ) = (u3 : ℂ) := fun k ↦ by
    simpa [hu, Units.smul_def, Pi.single_apply] using (congrFun hu3 k).symm
  refine ⟨u3, LinearMap.ext fun v ↦ ?_⟩
  have hv_sum : v = ∑ k : Fin 3, v k • Pi.single k 1 := by ext j; simp [Pi.single_apply]
  have hDv : D v = (u3 : ℂ) • v := by
    conv_lhs => rw [hv_sum]; rw [map_sum]
    conv_rhs => rw [hv_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, hu k, hu_eq k, smul_comm]
  change B v = (u3 : ℂ) • A v; rw [show B v = A (D v) from by simp [D], hDv, map_smul]

/-- Four points in general position lie in a unique $\mathrm{PGL}_3$-orbit of `stdFourPoints`. -/
theorem existsUnique_pgl_smul_stdFourPoints {pts : Fin 4 → ℙ ℂ (Fin 3 → ℂ)}
    (h : IsInDelPezzoGeneralPosition pts) :
    ∃! g : PGL(3, ℂ), (fun i ↦ g • stdFourPoints i) = pts := by
  obtain ⟨A, hA, huniq⟩ := exists_linearEquiv_comp_stdFourPoints h
  let gA : GL (Fin 3) ℂ :=
    Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv A)
  have hgA_apply : ∀ v : Fin 3 → ℂ, gA • v = A v := fun v ↦ by
    change (Matrix.GeneralLinearGroup.toLin gA).toLinearEquiv v = A v; simp [gA]
  have hgA : (fun i ↦ (Matrix.ProjGenLinGroup.mk gA : PGL(3, ℂ)) • stdFourPoints i) = pts := by
    ext i; rw [stdFourPoints_def, Projectivization.PGL.mk_smul_mk, ← hA i, stdFourPoints_def,
      Projectivization.map_mk]
    exact (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨1, by simp [hgA_apply]⟩
  refine ⟨Matrix.ProjGenLinGroup.mk gA, hgA, fun g hg ↦ ?_⟩
  induction g using Matrix.ProjGenLinGroup.induction_on with | mk gB =>
  let B : (Fin 3 → ℂ) ≃ₗ[ℂ] (Fin 3 → ℂ) := (Matrix.GeneralLinearGroup.toLin gB).toLinearEquiv
  have hB : ∀ i : Fin 4,
      Projectivization.map B.toLinearMap B.injective (stdFourPoints i) = pts i := fun i ↦ by
    have hi := congrFun hg i; rw [stdFourPoints_def, Projectivization.PGL.mk_smul_mk] at hi
    rw [← hi, stdFourPoints_def, Projectivization.map_mk]; rfl
  obtain ⟨c, hc⟩ := huniq B hB
  rw [Matrix.ProjGenLinGroup.mk_eq_mk_iff]; refine ⟨c⁻¹, Units.ext ?_⟩
  have hBA : gB.1 = (c : ℂ) • gA.1 := by
    ext i j; have hv := congrFun (LinearMap.congr_fun hc (Pi.single j 1)) i
    have hBv : B (Pi.single j 1) i = gB.1 i j := by change Matrix.mulVec gB.1 _ i = _; simp
    have hAv : A (Pi.single j 1) i = gA.1 i j := by
      rw [← hgA_apply]; change Matrix.mulVec gA.1 _ i = _; simp
    simpa [hBv, hAv] using hv
  have hsc : Matrix.scalar (Fin 3) ((c⁻¹ : ℂˣ) : ℂ) =
      (c : ℂ)⁻¹ • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    ext x y; simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply]
  rw [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, hBA, hsc, Matrix.smul_mul,
    Matrix.mul_smul, mul_one, smul_smul, mul_inv_cancel₀ c.ne_zero, one_smul]

end SymmetryAndNormalization

section ExplicitConfiguration

private def explicitVecNat : Fin 8 → Fin 3 → ℕ
  | 0 => ![1, 0, 0] | 1 => ![0, 1, 0] | 2 => ![0, 0, 1] | 3 => ![1, 1, 1]
  | 4 => ![1, 2, 3] | 5 => ![1, 3, 4] | 6 => ![1, 4, 8] | 7 => ![1, 5, 11]

/-- Explicit integer-coordinate vector lifts in $\mathbb{C}^3$ of eight points in del Pezzo general
position: $(1,0,0), (0,1,0), (0,0,1), (1,1,1), (1,2,3), (1,3,4), (1,4,8), (1,5,11)$. -/
def explicitGeneralPositionVec (i : Fin 8) (j : Fin 3) : ℂ := (explicitVecNat i j : ℂ)

/-- Definitional unfolding of `explicitGeneralPositionVec`. -/
theorem explicitGeneralPositionVec_def (i : Fin 8) :
    explicitGeneralPositionVec i = match i with
      | 0 => ![1, 0, 0] | 1 => ![0, 1, 0] | 2 => ![0, 0, 1] | 3 => ![1, 1, 1]
      | 4 => ![1, 2, 3] | 5 => ![1, 3, 4] | 6 => ![1, 4, 8] | 7 => ![1, 5, 11] := by
  ext j; fin_cases i <;> fin_cases j <;> simp [explicitGeneralPositionVec, explicitVecNat]

/-- Every lift in `explicitGeneralPositionVec` is nonzero. -/
theorem explicitGeneralPositionVec_ne_zero (i : Fin 8) : explicitGeneralPositionVec i ≠ 0 := by
  have hint : ∀ k : Fin 8, ∃ j : Fin 3, explicitVecNat k j ≠ 0 := by decide
  obtain ⟨j, hj⟩ := hint i
  exact fun h ↦ hj (Nat.cast_eq_zero.mp (congrFun h j))

/-- The explicit eight-point rational configuration in $\mathbb{P}^2(\mathbb{C})$. -/
noncomputable def explicitGeneralPositionEight (i : Fin 8) : ℙ ℂ (Fin 3 → ℂ) :=
  Projectivization.mk ℂ (explicitGeneralPositionVec i) (explicitGeneralPositionVec_ne_zero i)

/-- Definitional unfolding of `explicitGeneralPositionEight`. -/
theorem explicitGeneralPositionEight_def (i : Fin 8) :
    explicitGeneralPositionEight i =
      Projectivization.mk ℂ (explicitGeneralPositionVec i)
        (explicitGeneralPositionVec_ne_zero i) := by rfl

/-- Explicit $r$-point configuration ($0 \le r \le 8$) obtained by restricting
`explicitGeneralPositionEight` to the first $r$ indices. -/
noncomputable def explicitGeneralPosition (r : ℕ) (hr : r ≤ 8) (i : Fin r) : ℙ ℂ (Fin 3 → ℂ) :=
  explicitGeneralPositionEight (Fin.castLE hr i)

/-- Definitional unfolding of `explicitGeneralPosition`. -/
theorem explicitGeneralPosition_def (r : ℕ) (hr : r ≤ 8) (i : Fin r) :
    explicitGeneralPosition r hr i = explicitGeneralPositionEight (Fin.castLE hr i) := by rfl

private def invMod31Nat {n : ℕ} (M : Fin n → Fin n → ℕ) : Fin n → Fin n → ℕ :=
  (Fin.foldl n (fun (AB : (Fin n → Fin n → ℕ) × (Fin n → Fin n → ℕ)) i ↦
    let A := AB.1; let B := AB.2
    let piv := ((List.finRange n).find? (fun r ↦ decide (i.1 ≤ r.1 ∧ A r i % 31 ≠ 0))).getD i
    let A₁ : Fin n → Fin n → ℕ := fun r c ↦
      if r == i then A piv c else if r == piv then A i c else A r c
    let B₁ : Fin n → Fin n → ℕ := fun r c ↦
      if r == i then B piv c else if r == piv then B i c else B r c
    let invP := ((List.range 31).find? (fun y ↦ (A₁ i i * y) % 31 == 1)).getD 0
    let A₂ : Fin n → Fin n → ℕ := fun r c ↦
      if r == i then (invP * A₁ i c) % 31 else A₁ r c % 31
    let B₂ : Fin n → Fin n → ℕ := fun r c ↦
      if r == i then (invP * B₁ i c) % 31 else B₁ r c % 31
    (fun r c ↦ if r == i then A₂ r c else (A₂ r c + 31 - (A₂ r i * A₂ i c) % 31) % 31,
     fun r c ↦ if r == i then B₂ r c else (B₂ r c + 31 - (A₂ r i * B₂ i c) % 31) % 31))
    (fun r c ↦ M r c % 31, fun r c ↦ if r == c then 1 else 0)).2

private def checkMulMod31 {n : ℕ} (N M : Fin n → Fin n → ℕ) : Bool :=
  (List.finRange n).all fun i ↦ (List.finRange n).all fun j ↦
    (((List.finRange n).map fun k ↦ N i k * M k j).sum % 31) == (if i == j then 1 else 0)

private lemma det_nat_cast_complex_ne_zero {n : ℕ} (N M : Fin n → Fin n → ℕ)
    (h : checkMulMod31 N M = true) :
    (Matrix.of fun r c ↦ (M r c : ℂ)).det ≠ 0 := by
  let N31 : Matrix (Fin n) (Fin n) (ZMod 31) := fun i j ↦ (N i j : ZMod 31)
  let M31 : Matrix (Fin n) (Fin n) (ZMod 31) := fun i j ↦ (M i j : ZMod 31)
  have hmul31 : N31 * M31 = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [checkMulMod31, List.all_eq_true, beq_iff_eq] at h
    have hij := h i (List.mem_finRange i) j (List.mem_finRange j)
    have hij' : (((List.finRange n).map fun k ↦ N i k * M k j).sum % 31) =
        if i = j then 1 else 0 := by simpa [beq_iff_eq] using hij
    have hsum_eq : (∑ k : Fin n, N i k * M k j) =
        ((List.finRange n).map fun k ↦ N i k * M k j).sum := by
      rw [← List.sum_toFinset _ (List.nodup_finRange n)]
      exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
    have hcast : ((∑ k : Fin n, N i k * M k j : ℕ) : ZMod 31) =
        ((if i = j then 1 else 0 : ℕ) : ZMod 31) := by
      rw [hsum_eq, ← ZMod.natCast_mod _ 31, hij']
    simpa [N31, M31] using hcast
  let MZ : Matrix (Fin n) (Fin n) ℤ := fun i j ↦ (M i j : ℤ)
  have hdet_z : MZ.det ≠ 0 := fun hz ↦ by
    have hdet31 := congrArg Matrix.det hmul31
    have hmap31 : M31 = (Int.castRingHom (ZMod 31)).mapMatrix MZ := by
      ext x y; change (M x y : ZMod 31) = (Int.castRingHom (ZMod 31)) (M x y : ℤ); simp
    rw [Matrix.det_mul, hmap31, ← RingHom.map_det, hz, map_zero, mul_zero,
      Matrix.det_one] at hdet31
    exact (by decide : (0 : ZMod 31) ≠ 1) hdet31
  have hmapC : (Matrix.of fun r c ↦ (M r c : ℂ)) = (Int.castRingHom ℂ).mapMatrix MZ := by
    ext x y; change (M x y : ℂ) = (Int.castRingHom ℂ) (M x y : ℤ); simp
  rw [hmapC, ← RingHom.map_det]; exact Int.cast_ne_zero.mpr hdet_z

private def deg2Exp : Fin 6 → Fin 3 → ℕ
  | 0 => ![2, 0, 0] | 1 => ![1, 1, 0] | 2 => ![1, 0, 1]
  | 3 => ![0, 2, 0] | 4 => ![0, 1, 1] | 5 => ![0, 0, 2]

private def deg3Exp : Fin 10 → Fin 3 → ℕ
  | 0 => ![3, 0, 0] | 1 => ![2, 1, 0] | 2 => ![2, 0, 1] | 3 => ![1, 2, 0] | 4 => ![1, 1, 1]
  | 5 => ![1, 0, 2] | 6 => ![0, 3, 0] | 7 => ![0, 2, 1] | 8 => ![0, 1, 2] | 9 => ![0, 0, 3]

private lemma isHomogeneous_eq_sum_exp {d k : ℕ} (exp : Fin k → Fin 3 → ℕ)
    (hsum : ∀ m : Fin k, exp m 0 + exp m 1 + exp m 2 = d)
    (hinj_pair : ∀ m₁ m₂ : Fin k, exp m₁ 0 = exp m₂ 0 → exp m₁ 1 = exp m₂ 1 → m₁ = m₂)
    (hsurj : ∀ t : Fin 3 →₀ ℕ, t.degree = d →
      ∃ m : Fin k, Finsupp.equivFunOnFinite.symm (exp m) = t)
    (P : MvPolynomial (Fin 3) ℂ) (hP : P.IsHomogeneous d) :
    P = ∑ m : Fin k, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (exp m))
      (P.coeff (Finsupp.equivFunOnFinite.symm (exp m))) := by
  ext t; rw [MvPolynomial.coeff_sum]
  by_cases ht : t.degree = d
  · obtain ⟨m, rfl⟩ := hsurj t ht
    rw [Finset.sum_eq_single m (fun m' _ hm' ↦ by
      rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
      exact fun heq ↦ absurd (hinj_pair m' m (by simpa using DFunLike.congr_fun heq 0)
        (by simpa using DFunLike.congr_fun heq 1)) hm')
      (fun hm0 ↦ (hm0 (Finset.mem_univ m)).elim),
      MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · rw [hP.coeff_eq_zero ht]
    refine (Finset.sum_eq_zero fun m _ ↦ ?_).symm
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]; rintro rfl
    exact absurd (by rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]; simpa using hsum m) ht

private lemma isHomogeneous_two_eq_sum (Q : MvPolynomial (Fin 3) ℂ) (hQ : Q.IsHomogeneous 2) :
    Q = ∑ m : Fin 6, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (deg2Exp m))
      (Q.coeff (Finsupp.equivFunOnFinite.symm (deg2Exp m))) :=
  isHomogeneous_eq_sum_exp deg2Exp (by decide) (by decide) (fun t ht ↦ by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at ht
    have hbij : ∀ a b c : Fin 3, a.1 + b.1 + c.1 = 2 →
        ∃ m : Fin 6, deg2Exp m 0 = a.1 ∧ deg2Exp m 1 = b.1 ∧ deg2Exp m 2 = c.1 := by decide
    obtain ⟨m, h0, h1, h2⟩ := hbij ⟨t 0, by omega⟩ ⟨t 1, by omega⟩ ⟨t 2, by omega⟩ ht
    exact ⟨m, by ext i; fin_cases i <;> simp [h0, h1, h2]⟩) Q hQ

private lemma isHomogeneous_three_eq_sum (F : MvPolynomial (Fin 3) ℂ) (hF : F.IsHomogeneous 3) :
    F = ∑ m : Fin 10, MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (deg3Exp m))
      (F.coeff (Finsupp.equivFunOnFinite.symm (deg3Exp m))) :=
  isHomogeneous_eq_sum_exp deg3Exp (by decide) (by decide) (fun t ht ↦ by
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at ht
    have hbij : ∀ a b c : Fin 4, a.1 + b.1 + c.1 = 3 →
        ∃ m : Fin 10, deg3Exp m 0 = a.1 ∧ deg3Exp m 1 = b.1 ∧ deg3Exp m 2 = c.1 := by decide
    obtain ⟨m, h0, h1, h2⟩ := hbij ⟨t 0, by omega⟩ ⟨t 1, by omega⟩ ⟨t 2, by omega⟩ ht
    exact ⟨m, by ext i; fin_cases i <;> simp [h0, h1, h2]⟩) F hF

private lemma mk_natVec_injective {r : ℕ} (V : Fin r → Fin 3 → ℕ)
    (hV0 : ∀ i, (fun j ↦ (V i j : ℂ)) ≠ 0)
    (hcross : ∀ a b : Fin r, a ≠ b → ∃ p q : Fin 3, V a p * V b q ≠ V b p * V a q) :
    Function.Injective (fun i ↦ Projectivization.mk ℂ (fun j ↦ (V i j : ℂ)) (hV0 i)) := by
  intro a b hab; by_contra hne
  obtain ⟨p, q, hpq⟩ := hcross a b hne
  rw [Projectivization.mk_eq_mk_iff'] at hab; obtain ⟨u, hu⟩ := hab
  have hp : u * (V b p : ℂ) = (V a p : ℂ) := congrFun hu p
  have hq : u * (V b q : ℂ) = (V a q : ℂ) := congrFun hu q
  exact hpq (Nat.cast_injective (R := ℂ) (by
    push_cast; linear_combination -(V b q : ℂ) * hp + (V b p : ℂ) * hq))

private lemma no_collinear_of_natVec {r : ℕ} (V : Fin r → Fin 3 → ℕ)
    (hV0 : ∀ i, (fun j ↦ (V i j : ℂ)) ≠ 0)
    (hdet : ∀ i j k : Fin r, i < j → j < k →
      (Matrix.of ![(fun c ↦ (V i c : ℤ)), (fun c ↦ (V j c : ℤ)), (fun c ↦ (V k c : ℤ))]).det ≠ 0)
    (ι : Fin 3 ↪ Fin r) (L : MvPolynomial (Fin 3) ℂ) (hL : L.IsHomogeneous 1)
    (hvan : ∀ k : Fin 3,
      MvPolynomial.eval (Projectivization.mk ℂ (fun j ↦ (V (ι k) j : ℂ)) (hV0 (ι k))).rep L = 0) :
    L = 0 := by
  let s : Finset (Fin r) := Finset.univ.map ι
  have hsc : s.card = 3 := by simp [s]
  let emb := s.orderEmbOfFin hsc
  have hsurj : ∀ m : Fin 3, ∃ k : Fin 3, ι k = emb m := fun m ↦ by
    obtain ⟨k, _, hk⟩ := Finset.mem_map.mp (s.orderEmbOfFin_mem hsc m); exact ⟨k, hk⟩
  choose f hf using hsurj
  have hvan_emb : ∀ m : Fin 3, MvPolynomial.eval (fun j ↦ (V (emb m) j : ℂ)) L = 0 := fun m ↦ by
    rw [← projPolyVanishes_mk_iff_of_isHomogeneous hL _ (hV0 _), ← hf m,
      projPolyVanishes_iff_eval_rep hL]; exact hvan (f m)
  have hmat : (Matrix.of fun m : Fin 3 ↦ (fun j : Fin 3 ↦ (V (emb m) j : ℂ))) =
      (Matrix.of ![(fun c ↦ (V (emb 0) c : ℤ)), (fun c ↦ (V (emb 1) c : ℤ)),
        (fun c ↦ (V (emb 2) c : ℤ))]).map (Int.castRingHom ℂ) := by
    ext a b; fin_cases a <;> simp
  have hdet_ne : Matrix.det (fun m : Fin 3 ↦ (fun j : Fin 3 ↦ (V (emb m) j : ℂ))) ≠ 0 := by
    change (Matrix.of fun m : Fin 3 ↦ (fun j : Fin 3 ↦ (V (emb m) j : ℂ))).det ≠ 0
    rw [hmat, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact Int.cast_ne_zero.mpr
      (hdet _ _ _ (emb.strictMono (by decide)) (emb.strictMono (by decide)))
  exact (forall_isHomogeneous_one_eq_zero_iff_det_ne_zero _).mpr hdet_ne L hL hvan_emb

private def omitTwoList (a b : Fin 8) : List (Fin 8) :=
  (List.finRange 8).filter (fun x ↦ decide (x ≠ a ∧ x ≠ b))

private def conicMatFor (V : Fin 8 → Fin 3 → ℕ) (a b : Fin 8) (r m : Fin 6) : ℕ :=
  let p := V ((omitTwoList a b).getD r.1 0)
  let e := deg2Exp m
  p 0 ^ e 0 * p 1 ^ e 1 * p 2 ^ e 2

private lemma no_conic_of_natVec (V : Fin 8 → Fin 3 → ℕ)
    (hV0 : ∀ i, (fun j ↦ (V i j : ℂ)) ≠ 0)
    (hinv : ∀ a b : Fin 8, a < b →
      checkMulMod31 (invMod31Nat (conicMatFor V a b)) (conicMatFor V a b) = true)
    (ι : Fin 6 ↪ Fin 8) (Q : MvPolynomial (Fin 3) ℂ) (hQ : Q.IsHomogeneous 2)
    (hvan : ∀ k : Fin 6,
      MvPolynomial.eval (Projectivization.mk ℂ (fun j ↦ (V (ι k) j : ℂ)) (hV0 (ι k))).rep Q = 0) :
    Q = 0 := by
  have hvan' : ∀ k : Fin 6, MvPolynomial.eval (fun j ↦ (V (ι k) j : ℂ)) Q = 0 := fun k ↦ by
    rw [← projPolyVanishes_mk_iff_of_isHomogeneous hQ _ (hV0 _), projPolyVanishes_iff_eval_rep hQ]
    exact hvan k
  let S : Finset (Fin 8) := Finset.univ.map ι
  have hSc : Sᶜ.card = 2 := by rw [Finset.card_compl, Fintype.card_fin]; simp [S]
  obtain ⟨x₀, y₀, hxy₀, hSc_eq⟩ := Finset.card_eq_two.mp hSc
  obtain ⟨a, b, hab, hmem_S⟩ : ∃ a b : Fin 8, a < b ∧ ∀ z : Fin 8, z ≠ a → z ≠ b → z ∈ S := by
    rcases lt_trichotomy x₀ y₀ with hlt | rfl | hgt
    · refine ⟨x₀, y₀, hlt, fun z hza hzb ↦ ?_⟩
      by_contra hz; have : z ∈ ({x₀, y₀} : Finset (Fin 8)) := hSc_eq ▸ Finset.mem_compl.mpr hz
      simp [hza, hzb] at this
    · exact (hxy₀ rfl).elim
    · refine ⟨y₀, x₀, hgt, fun z hza hzb ↦ ?_⟩
      by_contra hz; have : z ∈ ({x₀, y₀} : Finset (Fin 8)) := hSc_eq ▸ Finset.mem_compl.mpr hz
      simp [hza, hzb] at this
  let coeffVec : Fin 6 → ℂ := fun m ↦ Q.coeff (Finsupp.equivFunOnFinite.symm (deg2Exp m))
  have hne_all : ∀ (x y : Fin 8) (r : Fin 6), x < y →
      (omitTwoList x y).getD r.1 0 ≠ x ∧ (omitTwoList x y).getD r.1 0 ≠ y := by decide
  have hmul : (Matrix.of fun r m ↦ (conicMatFor V a b r m : ℂ)) *ᵥ coeffVec = 0 := by
    ext r
    obtain ⟨k, _, hk⟩ := Finset.mem_map.mp (hmem_S _ (hne_all a b r hab).1 (hne_all a b r hab).2)
    have hval := hvan' k
    rw [hk, isHomogeneous_two_eq_sum Q hQ, map_sum] at hval
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, conicMatFor, Pi.zero_apply]
    rw [← hval]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply, coeffVec]; push_cast; ring
  have hc0 := Matrix.eq_zero_of_mulVec_eq_zero
    (det_nat_cast_complex_ne_zero _ _ (hinv a b hab)) hmul
  rw [isHomogeneous_two_eq_sum Q hQ]
  exact Finset.sum_eq_zero fun m _ ↦ by
    simp [show Q.coeff (Finsupp.equivFunOnFinite.symm (deg2Exp m)) = 0 from congrFun hc0 m]

private def omitOneList (s : Fin 8) : List (Fin 8) :=
  (List.finRange 8).filter (fun x ↦ decide (x ≠ s))

private def cubicMatNat (s : Fin 8) (r m : Fin 10) : ℕ :=
  let e := deg3Exp m
  if r.1 < 7 then
    let p := explicitVecNat ((omitOneList s).getD r.1 0)
    p 0 ^ e 0 * p 1 ^ e 1 * p 2 ^ e 2
  else
    let j : Fin 3 := ⟨min (r.1 - 7) 2, by omega⟩
    let p := explicitVecNat s
    e j * (p 0 ^ (e 0 - if j == 0 then 1 else 0) *
      p 1 ^ (e 1 - if j == 1 then 1 else 0) * p 2 ^ (e 2 - if j == 2 then 1 else 0))

private def cubicInvMod31 : Fin 8 → Fin 10 → Fin 10 → ℕ
  | 0 => ![![0,0,0,0,0,0,0,21,0,0], ![0,0,0,0,0,0,0,0,1,0], ![0,0,0,0,0,0,0,0,0,1],
      ![20,24,2,29,20,13,17,4,22,5], ![4,16,21,3,15,3,5,5,15,17], ![14,16,30,8,9,16,20,24,11,27],
      ![1,0,0,0,0,0,0,0,0,0], ![26,29,25,2,8,12,3,4,8,25], ![28,7,16,20,10,18,17,4,5,18],
      ![0,1,0,0,0,0,0,0,0,0]]
  | 1 => ![![1,0,0,0,0,0,0,0,0,0], ![5,14,12,22,7,1,15,4,3,24], ![19,8,15,9,21,24,5,26,2,6],
      ![0,0,0,0,0,0,0,1,0,0], ![10,21,22,21,12,23,5,6,8,28], ![20,14,9,28,2,24,10,2,9,23],
      ![0,0,0,0,0,0,0,0,21,0], ![0,0,0,0,0,0,0,0,0,1], ![7,4,5,13,20,21,27,23,19,11],
      ![0,1,0,0,0,0,0,0,0,0]]
  | 2 => ![![1,0,0,0,0,0,0,0,0,0], ![20,8,16,24,15,12,6,18,4,29], ![11,10,5,6,28,6,6,26,11,1],
      ![11,29,7,29,25,28,24,30,19,0], ![6,15,5,0,3,6,11,30,30,13], ![0,0,0,0,0,0,0,1,0,0],
      ![0,1,0,0,0,0,0,0,0,0], ![13,30,30,3,22,10,15,19,28,29], ![0,0,0,0,0,0,0,0,1,0],
      ![0,0,0,0,0,0,0,0,0,21]]
  | 3 => ![![1,0,0,0,0,0,0,0,0,0], ![6,16,12,23,18,8,22,26,17,28], ![14,17,23,18,21,28,8,22,15,3],
      ![28,23,0,5,25,19,14,11,26,22], ![2,6,29,3,22,10,6,27,21,13], ![20,29,25,3,30,23,13,22,13,27],
      ![0,1,0,0,0,0,0,0,0,0], ![7,21,18,16,26,1,7,12,13,18], ![15,11,16,25,13,4,23,25,9,3],
      ![0,0,1,0,0,0,0,0,0,0]]
  | 4 => ![![1,0,0,0,0,0,0,0,0,0], ![20,23,8,24,17,30,21,4,26,2], ![23,28,11,18,6,26,10,24,24,24],
      ![9,15,7,0,21,28,2,11,19,7], ![24,19,13,5,0,27,25,4,25,7], ![14,0,29,5,17,25,25,23,30,27],
      ![0,1,0,0,0,0,0,0,0,0], ![3,11,27,16,15,3,18,23,24,29], ![30,27,28,26,17,16,23,4,7,28],
      ![0,0,1,0,0,0,0,0,0,0]]
  | 5 => ![![1,0,0,0,0,0,0,0,0,0], ![22,12,26,10,12,27,30,18,4,8], ![9,25,4,14,20,18,26,2,11,8],
      ![14,6,27,13,21,15,1,20,8,5], ![2,20,9,6,27,1,29,30,14,28], ![30,15,7,22,29,24,29,7,9,6],
      ![0,1,0,0,0,0,0,0,0,0], ![10,3,27,21,9,27,25,21,5,6], ![5,11,23,8,6,12,15,26,11,1],
      ![0,0,1,0,0,0,0,0,0,0]]
  | 6 => ![![1,0,0,0,0,0,0,0,0,0], ![9,30,18,23,0,19,25,16,9,21], ![6,27,4,15,14,24,30,22,24,3],
      ![23,9,6,25,6,0,4,22,15,26], ![4,14,13,1,24,26,22,26,20,2], ![23,19,12,6,14,29,20,21,14,24],
      ![0,1,0,0,0,0,0,0,0,0], ![17,11,25,26,11,16,23,0,6,27], ![10,13,14,29,24,10,0,17,5,21],
      ![0,0,1,0,0,0,0,0,0,0]]
  | 7 => ![![1,0,0,0,0,0,0,0,0,0], ![30,0,18,22,1,27,11,11,21,2], ![11,28,13,26,5,2,0,6,22,6],
      ![14,5,20,27,14,4,7,9,1,2], ![1,15,11,18,10,20,13,0,5,16], ![17,26,7,13,30,19,13,21,11,30],
      ![0,1,0,0,0,0,0,0,0,0], ![0,13,2,14,11,26,7,22,10,22], ![19,5,21,5,22,26,11,24,23,15],
      ![0,0,1,0,0,0,0,0,0,0]]

private lemma cubicMatNat_inv (s : Fin 8) :
    checkMulMod31 (cubicInvMod31 s) (cubicMatNat s) = true := by
  fin_cases s <;> decide

/-- The explicit eight-point rational configuration `explicitGeneralPositionEight` lies in del
Pezzo general position. -/
theorem isInDelPezzoGeneralPosition_explicitGeneralPositionEight :
    IsInDelPezzoGeneralPosition explicitGeneralPositionEight := by
  refine ⟨mk_natVec_injective explicitVecNat explicitGeneralPositionVec_ne_zero
      (fun a ↦ by fin_cases a <;> decide),
    no_collinear_of_natVec explicitVecNat explicitGeneralPositionVec_ne_zero
      (fun i ↦ by fin_cases i <;> decide),
    no_conic_of_natVec explicitVecNat explicitGeneralPositionVec_ne_zero
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> first | omega | decide), ?_⟩
  intro ι F hF hvan hsing
  have hsurj : Function.Surjective ι := Finite.surjective_of_injective ι.injective
  have hvan_all : ∀ z : Fin 8, MvPolynomial.eval (explicitGeneralPositionVec z) F = 0 := fun z ↦ by
    obtain ⟨k, rfl⟩ := hsurj z
    rw [← projPolyVanishes_mk_iff_of_isHomogeneous hF _ (explicitGeneralPositionVec_ne_zero _),
      ← explicitGeneralPositionEight_def, projPolyVanishes_iff_eval_rep hF]
    exact hvan k
  let s := ι 0
  have hsing' : ∀ j : Fin 3,
      MvPolynomial.eval (explicitGeneralPositionVec s) (MvPolynomial.pderiv j F) = 0 := fun j ↦ by
    rw [← projPolyVanishes_mk_iff_of_isHomogeneous hF.pderiv _
      (explicitGeneralPositionVec_ne_zero _), ← explicitGeneralPositionEight_def,
      projPolyVanishes_iff_eval_rep hF.pderiv]
    exact hsing j
  let coeffVec : Fin 10 → ℂ := fun m ↦ F.coeff (Finsupp.equivFunOnFinite.symm (deg3Exp m))
  have hmul : (Matrix.of fun r m ↦ (cubicMatNat s r m : ℂ)) *ᵥ coeffVec = 0 := by
    ext r; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    by_cases hr7 : r.1 < 7
    · have hval := hvan_all ((omitOneList s).getD r.1 0)
      rw [isHomogeneous_three_eq_sum F hF, map_sum] at hval
      rw [← hval]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
      simp only [cubicMatNat, hr7, ↓reduceIte, Finsupp.equivFunOnFinite_symm_apply_apply,
        explicitGeneralPositionVec, coeffVec]; push_cast; ring
    · let j : Fin 3 := ⟨min (r.1 - 7) 2, by omega⟩
      have hval := hsing' j
      rw [isHomogeneous_three_eq_sum F hF, map_sum, map_sum] at hval
      rw [← hval]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [MvPolynomial.pderiv_monomial, MvPolynomial.eval_monomial,
        Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
      simp only [cubicMatNat, hr7, ↓reduceIte, Finsupp.coe_tsub, Pi.sub_apply,
        Finsupp.single_apply, Finsupp.equivFunOnFinite_symm_apply_apply,
        explicitGeneralPositionVec, coeffVec, beq_iff_eq]
      have heq_j : (⟨min (r.1 - 7) 2, by omega⟩ : Fin 3) = j := rfl
      rw [heq_j]; push_cast; ring
  have hc0 := Matrix.eq_zero_of_mulVec_eq_zero
    (det_nat_cast_complex_ne_zero _ _ (cubicMatNat_inv s)) hmul
  rw [isHomogeneous_three_eq_sum F hF]
  exact Finset.sum_eq_zero fun m _ ↦ by
    simp [show F.coeff (Finsupp.equivFunOnFinite.symm (deg3Exp m)) = 0 from congrFun hc0 m]

/-- For every $0 \le r \le 8$, `explicitGeneralPosition r hr` lies in del Pezzo general
position. -/
theorem isInDelPezzoGeneralPosition_explicitGeneralPosition (r : ℕ) (hr : r ≤ 8) :
    IsInDelPezzoGeneralPosition (explicitGeneralPosition r hr) :=
  isInDelPezzoGeneralPosition_explicitGeneralPositionEight.comp_embedding
    ⟨Fin.castLE hr, Fin.castLE_injective hr⟩

/-- The standard four-point projective frame `stdFourPoints` lies in del Pezzo general position. -/
theorem isInDelPezzoGeneralPosition_stdFourPoints :
    IsInDelPezzoGeneralPosition stdFourPoints := by
  have heq : stdFourPoints = explicitGeneralPosition 4 (by decide) := by
    ext i; rw [stdFourPoints_def, explicitGeneralPosition_def, explicitGeneralPositionEight_def]
    have hv : stdFourPointsVec i = explicitGeneralPositionVec (Fin.castLE (by decide) i) := by
      ext j; fin_cases i <;> fin_cases j <;>
        simp [stdFourPointsVec, explicitGeneralPositionVec, explicitVecNat]
    simp_rw [hv]
  rw [heq]; exact isInDelPezzoGeneralPosition_explicitGeneralPosition 4 (by decide)

end ExplicitConfiguration

section SharpnessCounterexamples

/-- Three distinct collinear points $[1:0:0], [0:1:0], [1:1:0]$ on $X_2 = 0$. -/
noncomputable def collinearThreePoints : Fin 3 → ℙ ℂ (Fin 3 → ℂ)
  | 0 => Projectivization.mk ℂ ![1, 0, 0] (fun h ↦ by simpa using congrFun h 0)
  | 1 => Projectivization.mk ℂ ![0, 1, 0] (fun h ↦ by simpa using congrFun h 1)
  | 2 => Projectivization.mk ℂ ![1, 1, 0] (fun h ↦ by simpa using congrFun h 0)

/-- Sharpness of the no-three-collinear condition. -/
theorem collinearThreePoints_sharpness :
    Function.Injective collinearThreePoints ∧
      (∀ k : Fin 3, projPolyVanishes (MvPolynomial.X 2) (collinearThreePoints k)) ∧
      ¬ IsInDelPezzoGeneralPosition collinearThreePoints := by
  have hX2 : (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℂ (2 : Fin 3)
  have hvan : ∀ k : Fin 3, projPolyVanishes (MvPolynomial.X 2) (collinearThreePoints k) :=
    fun k ↦ by
      fin_cases k <;> simp [collinearThreePoints, projPolyVanishes_mk_iff_of_isHomogeneous hX2]
  refine ⟨fun i j hij ↦ ?_, hvan, fun hgp ↦ MvPolynomial.X_ne_zero 2
    (hgp.no_three_collinear (Function.Embedding.refl _) (MvPolynomial.X 2) hX2 fun k ↦
      (projPolyVanishes_iff_eval_rep hX2 _).mp (hvan k))⟩
  fin_cases i <;> fin_cases j <;> first | rfl | (
    simp only [collinearThreePoints, Projectivization.mk_eq_mk_iff'] at hij
    obtain ⟨a, ha⟩ := hij
    have h0 := congrFun ha 0; have h1 := congrFun ha 1; simp_all)

private def conicSixNat : Fin 6 → Fin 3 → ℕ
  | 0 => ![3, 4, 5] | 1 => ![4, 3, 5] | 2 => ![5, 12, 13]
  | 3 => ![12, 5, 13] | 4 => ![8, 15, 17] | 5 => ![15, 8, 17]

private lemma conicSixVec_ne_zero (i : Fin 6) : (fun j : Fin 3 ↦ (conicSixNat i j : ℂ)) ≠ 0 := by
  have h0 : conicSixNat i 0 ≠ 0 := by fin_cases i <;> decide
  exact fun h ↦ h0 (Nat.cast_eq_zero.mp (congrFun h 0))

/-- Six distinct rational points on the smooth conic $X_0^2 + X_1^2 - X_2^2 = 0$. -/
noncomputable def conicSixPoints (i : Fin 6) : ℙ ℂ (Fin 3 → ℂ) :=
  Projectivization.mk ℂ (fun j ↦ (conicSixNat i j : ℂ)) (conicSixVec_ne_zero i)

/-- Sharpness of the no-six-on-conic condition. -/
theorem conicSixPoints_sharpness :
    Function.Injective conicSixPoints ∧
      (∀ ι : Fin 3 ↪ Fin 6, ∀ L : MvPolynomial (Fin 3) ℂ, L.IsHomogeneous 1 →
        (∀ k : Fin 3, MvPolynomial.eval (conicSixPoints (ι k)).rep L = 0) → L = 0) ∧
      (∀ k : Fin 6,
        projPolyVanishes (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2 ^ 2)
          (conicSixPoints k)) ∧
      ¬ IsInDelPezzoGeneralPosition conicSixPoints := by
  have hQ_hom : (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2 ^ 2 :
      MvPolynomial (Fin 3) ℂ).IsHomogeneous 2 :=
    ((MvPolynomial.isHomogeneous_X_pow 0 2).add (MvPolynomial.isHomogeneous_X_pow 1 2)).sub
      (MvPolynomial.isHomogeneous_X_pow 2 2)
  have hQ_van : ∀ k : Fin 6,
      projPolyVanishes (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - MvPolynomial.X 2 ^ 2)
        (conicSixPoints k) := fun k ↦ by
    rw [conicSixPoints, projPolyVanishes_mk_iff_of_isHomogeneous hQ_hom]
    fin_cases k <;> simp [conicSixNat] <;> norm_num
  refine ⟨mk_natVec_injective conicSixNat conicSixVec_ne_zero (by decide),
    no_collinear_of_natVec conicSixNat conicSixVec_ne_zero (by decide), hQ_van, fun hgp ↦ ?_⟩
  have h0 := hgp.no_six_on_conic (Function.Embedding.refl _) _ hQ_hom fun k ↦
    (projPolyVanishes_iff_eval_rep hQ_hom _).mp (hQ_van k)
  simpa using congrArg (MvPolynomial.eval ![1, 0, 0]) h0

private def nodalCubicNat (k : Fin 8) : Fin 3 → ℕ :=
  let t := k.1 + 1
  ![1, t ^ 2 - 1, t * (t ^ 2 - 1)]

private lemma nodalCubicVec_ne_zero (k : Fin 8) :
    (fun j : Fin 3 ↦ (nodalCubicNat k j : ℂ)) ≠ 0 :=
  fun h ↦ by simpa [nodalCubicNat] using congrFun h 0

/-- Eight distinct rational points $k \mapsto [1 : (k+1)^2 - 1 : (k+1)((k+1)^2 - 1)]$ on the nodal
cubic $X_0 X_2^2 - X_1^2 (X_1 + X_0) = 0$, singular at $p_0 = [1:0:0]$. -/
noncomputable def nodalCubicEightPoints (k : Fin 8) : ℙ ℂ (Fin 3 → ℂ) :=
  Projectivization.mk ℂ (fun j ↦ (nodalCubicNat k j : ℂ)) (nodalCubicVec_ne_zero k)

/-- Sharpness of the singular-cubic condition on eight points. -/
theorem nodalCubicEightPoints_sharpness :
    Function.Injective nodalCubicEightPoints ∧
      (∀ ι : Fin 3 ↪ Fin 8, ∀ L : MvPolynomial (Fin 3) ℂ, L.IsHomogeneous 1 →
        (∀ k : Fin 3, MvPolynomial.eval (nodalCubicEightPoints (ι k)).rep L = 0) → L = 0) ∧
      (∀ ι : Fin 6 ↪ Fin 8, ∀ Q : MvPolynomial (Fin 3) ℂ, Q.IsHomogeneous 2 →
        (∀ k : Fin 6, MvPolynomial.eval (nodalCubicEightPoints (ι k)).rep Q = 0) → Q = 0) ∧
      HasProjMultiplicityAtLeast (MvPolynomial.X (R := ℂ) 0 * MvPolynomial.X 2 ^ 2 -
        MvPolynomial.X 1 ^ 2 * (MvPolynomial.X 1 + MvPolynomial.X 0))
        (nodalCubicEightPoints 0) 2 ∧
      (∀ k : Fin 8, projPolyVanishes (MvPolynomial.X (R := ℂ) 0 * MvPolynomial.X 2 ^ 2 -
        MvPolynomial.X 1 ^ 2 * (MvPolynomial.X 1 + MvPolynomial.X 0))
        (nodalCubicEightPoints k)) ∧
      ¬ IsInDelPezzoGeneralPosition nodalCubicEightPoints := by
  let Fcub : MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.X 0 * MvPolynomial.X 2 ^ 2 -
      MvPolynomial.X 1 ^ 2 * (MvPolynomial.X 1 + MvPolynomial.X 0)
  have hF_hom : Fcub.IsHomogeneous 3 :=
    ((MvPolynomial.isHomogeneous_X ℂ 0).mul (MvPolynomial.isHomogeneous_X_pow 2 2)).sub
      ((MvPolynomial.isHomogeneous_X_pow 1 2).mul
        ((MvPolynomial.isHomogeneous_X ℂ 1).add (MvPolynomial.isHomogeneous_X ℂ 0)))
  have hF_van : ∀ k : Fin 8, projPolyVanishes Fcub (nodalCubicEightPoints k) := fun k ↦ by
    rw [nodalCubicEightPoints, projPolyVanishes_mk_iff_of_isHomogeneous hF_hom]
    fin_cases k <;> simp [Fcub, nodalCubicNat] <;> norm_num
  have hF_sing : HasProjMultiplicityAtLeast Fcub (nodalCubicEightPoints 0) 2 := by
    rw [hasProjMultiplicityAtLeast_two_iff_forall_pderiv hF_hom (by decide)]; intro j
    rw [← projPolyVanishes_iff_eval_rep hF_hom.pderiv, nodalCubicEightPoints,
      projPolyVanishes_mk_iff_of_isHomogeneous hF_hom.pderiv]
    fin_cases j <;> simp [Fcub, nodalCubicNat, Derivation.leibniz]
  refine ⟨mk_natVec_injective nodalCubicNat nodalCubicVec_ne_zero
      (fun a ↦ by fin_cases a <;> decide),
    no_collinear_of_natVec nodalCubicNat nodalCubicVec_ne_zero (fun i ↦ by fin_cases i <;> decide),
    no_conic_of_natVec nodalCubicNat nodalCubicVec_ne_zero
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> first | omega | decide),
    hF_sing, hF_van, fun hgp ↦ ?_⟩
  obtain ⟨_, h0_grad⟩ := (hasProjMultiplicityAtLeast_two_iff_of_isHomogeneous hF_hom _).mp hF_sing
  have hF0 := hgp.no_eight_singular_cubic (Function.Embedding.refl _) Fcub hF_hom
    (fun k ↦ (projPolyVanishes_iff_eval_rep hF_hom _).mp (hF_van k)) h0_grad
  simpa [Fcub] using congrArg (MvPolynomial.eval ![1, 0, 1]) hF0

end SharpnessCounterexamples

end AlgebraicGeometry
