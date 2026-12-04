module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.DiagonalRecursion
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.KunnethConormal

/-!
# Euler Characteristics of Diagonal-Twisted Line Bundles on Powers of a Smooth Curve

This module proves the characteristic-free geometric Euler-characteristic formula on finite
Cartesian powers $C^n$ of a connected smooth proper curve $C$ over a field $k$:

1. Inductive Cartesian powers `curvePow k C n`, coordinate projections `curvePowProj`, universal
   lifts `curvePowLift`, diagonal closed immersions `diagImm`, and diagonal ideal sheaves
   `diagIdeal` / line-bundle classes `diagClassPic`.
2. The main geometric–algebraic comparison `hasFiniteCohomClass_and_eulerCharClass_diagTwist`,
   identifying the Euler characteristic of a diagonal-twisted box tensor product on $C^n$ with
   `EvenCohom.diagIntegral` from `DiagonalRecursion`.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.BrillNoetherFormula
open scoped TensorProduct BigOperators

namespace AlgebraicGeometry

universe u

/-! ### 1. Cartesian Powers `C^n`, Projections, and Diagonals -/

section CurvePow

variable (k : Type u) [Field k] (C : Scheme.{u}) [Scheme.Over C (Spec (.of k))]

/-- Recursive construction of `(C^n, C^n ⟶ Spec k)`. -/
@[expose] def curvePowOver : ℕ → Σ X : Scheme.{u}, X ⟶ Spec (.of k)
  | 0 => ⟨Spec (.of k), 𝟙 _⟩
  | n + 1 =>
    let prev := curvePowOver n
    ⟨pullback prev.2 (C ↘ Spec (.of k)), pullback.fst prev.2 (C ↘ Spec (.of k)) ≫ prev.2⟩

/-- The `n`-th Cartesian power `C^n` of a `k`-scheme `C` over `Spec k`. -/
@[expose] def curvePow (n : ℕ) : Scheme.{u} := (curvePowOver k C n).1

instance instOverCurvePow (n : ℕ) : Scheme.Over (curvePow k C n) (Spec (.of k)) :=
  ⟨(curvePowOver k C n).2⟩

/-- First projection `C^{n+1} ⟶ C^n`. -/
@[expose] def curvePowFst (n : ℕ) : curvePow k C (n + 1) ⟶ curvePow k C n :=
  pullback.fst (curvePow k C n ↘ Spec (.of k)) (C ↘ Spec (.of k))

/-- Last-coordinate projection `C^{n+1} ⟶ C`. -/
@[expose] def curvePowSnd (n : ℕ) : curvePow k C (n + 1) ⟶ C :=
  pullback.snd (curvePow k C n ↘ Spec (.of k)) (C ↘ Spec (.of k))

instance instIsOverCurvePowFst (n : ℕ) :
    Scheme.Hom.IsOver (curvePowFst k C n) (Spec (.of k)) := ⟨rfl⟩

instance instIsOverCurvePowSnd (n : ℕ) :
    Scheme.Hom.IsOver (curvePowSnd k C n) (Spec (.of k)) :=
  ⟨pullback.condition.symm⟩

/-- `C^{n+1}` is the pullback of `C^n` and `C` over `Spec k`. -/
theorem isPullback_curvePow (n : ℕ) :
    IsPullback (curvePowFst k C n) (curvePowSnd k C n)
      (curvePow k C n ↘ Spec (.of k)) (C ↘ Spec (.of k)) :=
  IsPullback.of_hasPullback (curvePow k C n ↘ Spec (.of k)) (C ↘ Spec (.of k))

/-- Coordinate projection `C^n ⟶ C` onto the `c`-th factor. -/
def curvePowProj : ∀ {n : ℕ}, Fin n → (curvePow k C n ⟶ C)
  | 0, c => Fin.elim0 c
  | n + 1, c =>
    Fin.lastCases (curvePowSnd k C n) (fun i ↦ curvePowFst k C n ≫ curvePowProj i) c

@[simp]
theorem curvePowProj_last (n : ℕ) :
    curvePowProj k C (Fin.last n) = curvePowSnd k C n := by
  simp [curvePowProj]

@[simp]
theorem curvePowProj_castSucc {n : ℕ} (i : Fin n) :
    curvePowProj k C i.castSucc = curvePowFst k C n ≫ curvePowProj k C i := by
  simp [curvePowProj]

instance instIsOverCurvePowProj : ∀ {n : ℕ} (c : Fin n),
    Scheme.Hom.IsOver (curvePowProj k C c) (Spec (.of k))
  | 0, c => Fin.elim0 c
  | n + 1, c => by
    refine Fin.lastCases ?_ (fun i ↦ ?_) c
    · rw [curvePowProj_last]; infer_instance
    · rw [curvePowProj_castSucc]
      have _ := instIsOverCurvePowProj i
      infer_instance

private lemma comp_over_spec {X Y : Scheme.{u}} [Scheme.Over X (Spec (.of k))]
    [Scheme.Over Y (Spec (.of k))] (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of k))] :
    f ≫ (Y ↘ Spec (.of k)) = X ↘ Spec (.of k) :=
  HomIsOver.comp_over

private def curvePowLiftAux {T : Scheme.{u}} [Scheme.Over T (Spec (.of k))] :
    ∀ {n : ℕ} (f : Fin n → (T ⟶ C)) [∀ c, Scheme.Hom.IsOver (f c) (Spec (.of k))],
      { g : T ⟶ curvePow k C n // g ≫ (curvePow k C n ↘ Spec (.of k)) = T ↘ Spec (.of k) }
  | 0, _, _ => ⟨T ↘ Spec (.of k), Category.comp_id (T ↘ Spec (.of k))⟩
  | n + 1, f, _ =>
    have _ : ∀ i : Fin n, Scheme.Hom.IsOver (f i.castSucc) (Spec (.of k)) :=
      fun _ ↦ inferInstance
    let prev := curvePowLiftAux (fun i : Fin n ↦ f i.castSucc)
    let g : T ⟶ curvePow k C (n + 1) :=
      pullback.lift prev.1 (f (Fin.last n)) (prev.2.trans (comp_over_spec k (f (Fin.last n))).symm)
    ⟨g, by
      change g ≫ (curvePowFst k C n ≫ (curvePow k C n ↘ Spec (.of k))) = T ↘ Spec (.of k)
      rw [← Category.assoc]
      have hfst : g ≫ curvePowFst k C n = prev.1 := pullback.lift_fst _ _ _
      rw [hfst, prev.2]⟩

/-- Universal lift into `C^n` from an `n`-tuple of `Spec k`-morphisms `T ⟶ C`. -/
def curvePowLift {T : Scheme.{u}} [Scheme.Over T (Spec (.of k))] :
    ∀ {n : ℕ} (f : Fin n → (T ⟶ C)) [∀ c, Scheme.Hom.IsOver (f c) (Spec (.of k))],
      T ⟶ curvePow k C n :=
  fun f ↦ (curvePowLiftAux k C f).1

instance instIsOverCurvePowLift {T : Scheme.{u}} [Scheme.Over T (Spec (.of k))]
    {n : ℕ} (f : Fin n → (T ⟶ C)) [∀ c, Scheme.Hom.IsOver (f c) (Spec (.of k))] :
    Scheme.Hom.IsOver (curvePowLift k C f) (Spec (.of k)) :=
  ⟨(curvePowLiftAux k C f).2⟩

@[simp, reassoc]
theorem curvePowLift_comp_proj {T : Scheme.{u}} [Scheme.Over T (Spec (.of k))] :
    ∀ {n : ℕ} (f : Fin n → (T ⟶ C)) [∀ c, Scheme.Hom.IsOver (f c) (Spec (.of k))] (c : Fin n),
      curvePowLift k C f ≫ curvePowProj k C c = f c
  | 0, _, _, c => Fin.elim0 c
  | n + 1, f, _, c => by
    refine Fin.lastCases ?_ (fun i ↦ ?_) c
    · rw [curvePowProj_last]
      exact pullback.lift_snd _ _ _
    · rw [curvePowProj_castSucc, ← Category.assoc]
      have hfst : curvePowLift k C f ≫ curvePowFst k C n =
          curvePowLift k C (fun j : Fin n ↦ f j.castSucc) :=
        pullback.lift_fst _ _ _
      rw [hfst]
      exact curvePowLift_comp_proj (fun j : Fin n ↦ f j.castSucc) i

/-- Two `Spec k`-morphisms into `C^n` agree iff all their coordinate projections agree. -/
theorem curvePow_hom_ext {T : Scheme.{u}} [Scheme.Over T (Spec (.of k))] :
    ∀ {n : ℕ} {g₁ g₂ : T ⟶ curvePow k C n}
      [Scheme.Hom.IsOver g₁ (Spec (.of k))] [Scheme.Hom.IsOver g₂ (Spec (.of k))],
      (∀ c : Fin n, g₁ ≫ curvePowProj k C c = g₂ ≫ curvePowProj k C c) → g₁ = g₂
  | 0, g₁, g₂, _, _, _ => by
    have h1 : g₁ ≫ (curvePow k C 0 ↘ Spec (.of k)) = T ↘ Spec (.of k) := comp_over_spec k g₁
    have h2 : g₂ ≫ (curvePow k C 0 ↘ Spec (.of k)) = T ↘ Spec (.of k) := comp_over_spec k g₂
    change g₁ ≫ 𝟙 (curvePow k C 0) = T ↘ Spec (.of k) at h1
    change g₂ ≫ 𝟙 (curvePow k C 0) = T ↘ Spec (.of k) at h2
    rw [Category.comp_id] at h1 h2
    exact h1.trans h2.symm
  | n + 1, g₁, g₂, _, _, h => by
    refine pullback.hom_ext ?_ ?_
    · change g₁ ≫ curvePowFst k C n = g₂ ≫ curvePowFst k C n
      refine curvePow_hom_ext fun i ↦ ?_
      simpa [curvePowProj_castSucc, Category.assoc] using h i.castSucc
    · change g₁ ≫ curvePowSnd k C n = g₂ ≫ curvePowSnd k C n
      simpa [curvePowProj_last] using h (Fin.last n)

@[reassoc]
theorem comp_curvePowLift {T' T : Scheme.{u}} [Scheme.Over T' (Spec (.of k))]
    [Scheme.Over T (Spec (.of k))] (h : T' ⟶ T) [Scheme.Hom.IsOver h (Spec (.of k))]
    {n : ℕ} (f : Fin n → (T ⟶ C)) [∀ c, Scheme.Hom.IsOver (f c) (Spec (.of k))] :
    h ≫ curvePowLift k C f = curvePowLift k C (fun c ↦ h ≫ f c) := by
  refine curvePow_hom_ext k C fun c ↦ ?_
  rw [Category.assoc, curvePowLift_comp_proj, curvePowLift_comp_proj]

/-- `C^n` is proper over `Spec k` whenever `C` is proper over `Spec k`. -/
instance instIsProperCurvePow [IsProper (C ↘ Spec (.of k))] :
    ∀ n : ℕ, IsProper (curvePow k C n ↘ Spec (.of k))
  | 0 => inferInstanceAs (IsProper (𝟙 (Spec (.of k))))
  | n + 1 => by
    have _ := instIsProperCurvePow n
    have _ : IsProper (curvePowFst k C n) :=
      MorphismProperty.of_isPullback (isPullback_curvePow k C n).flip inferInstance
    change IsProper (curvePowFst k C n ≫ (curvePow k C n ↘ Spec (.of k)))
    infer_instance

/-- The square `C ×_k C`. -/
abbrev curveSq : Scheme.{u} := pullback (C ↘ Spec (.of k)) (C ↘ Spec (.of k))

instance instOverCurveSq : Scheme.Over (curveSq k C) (Spec (.of k)) :=
  ⟨pullback.fst (C ↘ Spec (.of k)) (C ↘ Spec (.of k)) ≫ (C ↘ Spec (.of k))⟩

instance instIsOverCurveSqFst :
    Scheme.Hom.IsOver (pullback.fst (C ↘ Spec (.of k)) (C ↘ Spec (.of k))) (Spec (.of k)) :=
  ⟨rfl⟩

instance instIsOverCurveSqSnd :
    Scheme.Hom.IsOver (pullback.snd (C ↘ Spec (.of k)) (C ↘ Spec (.of k))) (Spec (.of k)) :=
  ⟨pullback.condition.symm⟩

/-- Diagonal morphism `Δ : C ⟶ C ×_k C`. -/
def curveDiag : C ⟶ curveSq k C :=
  pullback.lift (𝟙 C) (𝟙 C) rfl

@[simp, reassoc]
theorem curveDiag_fst :
    curveDiag k C ≫ pullback.fst (C ↘ Spec (.of k)) (C ↘ Spec (.of k)) = 𝟙 C :=
  pullback.lift_fst _ _ _

@[simp, reassoc]
theorem curveDiag_snd :
    curveDiag k C ≫ pullback.snd (C ↘ Spec (.of k)) (C ↘ Spec (.of k)) = 𝟙 C :=
  pullback.lift_snd _ _ _

/-- Pair projection `C^n ⟶ C ×_k C` onto coordinates `(b, a)`. -/
def curvePowPair {n : ℕ} (b a : Fin n) : curvePow k C n ⟶ curveSq k C :=
  pullback.lift (curvePowProj k C b) (curvePowProj k C a)
    ((comp_over_spec k (curvePowProj k C b)).trans (comp_over_spec k (curvePowProj k C a)).symm)

@[simp, reassoc]
theorem curvePowPair_fst {n : ℕ} (b a : Fin n) :
    curvePowPair k C b a ≫ pullback.fst (C ↘ Spec (.of k)) (C ↘ Spec (.of k)) =
      curvePowProj k C b :=
  pullback.lift_fst _ _ _

@[simp, reassoc]
theorem curvePowPair_snd {n : ℕ} (b a : Fin n) :
    curvePowPair k C b a ≫ pullback.snd (C ↘ Spec (.of k)) (C ↘ Spec (.of k)) =
      curvePowProj k C a :=
  pullback.lift_snd _ _ _

/-- For distinct coordinates `b ≠ a`, the pair projection `C^n ⟶ C ×_k C` is flat. -/
theorem flat_curvePowPair {n : ℕ} {b a : Fin n} (hne : b ≠ a) :
    Flat (curvePowPair k C b a) := by
  have hn2 : 2 ≤ n := by
    by_contra h
    have hlt : n < 2 := Nat.lt_of_not_ge h
    have : Subsingleton (Fin n) := ⟨fun x y ↦ Fin.ext (by omega)⟩
    exact hne (Subsingleton.elim b a)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  -- Pick a bijection `e : Fin (m + 2) ≃ Fin (m + 2)` sending `Fin.last m.castSucc ↦ b` and
  -- `Fin.last (m + 1) ↦ a`.
  let i₀ : Fin (m + 2) := (Fin.last m).castSucc
  let i₁ : Fin (m + 2) := Fin.last (m + 1)
  have hi01 : i₀ ≠ i₁ := by
    intro h
    have hv := congrArg Fin.val h
    simp [i₀, i₁] at hv
  let e1 : Equiv.Perm (Fin (m + 2)) := Equiv.swap i₀ b
  let e2 : Equiv.Perm (Fin (m + 2)) := Equiv.swap (e1 i₁) a
  let e : Equiv.Perm (Fin (m + 2)) := e1.trans e2
  have he0 : e i₀ = b := by
    have h1 : e1 i₀ = b := Equiv.swap_apply_left i₀ b
    have hne1 : b ≠ e1 i₁ := by
      intro hb
      exact hi01 (e1.injective (h1.trans hb))
    change e2 (e1 i₀) = b
    rw [h1]
    exact Equiv.swap_apply_of_ne_of_ne hne1 hne
  have he1 : e i₁ = a := by
    change e2 (e1 i₁) = a
    exact Equiv.swap_apply_left (e1 i₁) a
  -- Compare `curvePowPair b a` with `pullback.snd : C^m ×_k (C ×_k C) ⟶ C ×_k C`.
  let P : Scheme.{u} := pullback (curvePow k C m ↘ Spec (.of k)) (curveSq k C ↘ Spec (.of k))
  let _ : Scheme.Over P (Spec (.of k)) :=
    ⟨pullback.fst (curvePow k C m ↘ Spec (.of k)) (curveSq k C ↘ Spec (.of k)) ≫
      (curvePow k C m ↘ Spec (.of k))⟩
  let q1 : P ⟶ curvePow k C m := pullback.fst _ _
  let q2 : P ⟶ curveSq k C := pullback.snd _ _
  have hq2_over : q2 ≫ (curveSq k C ↘ Spec (.of k)) = P ↘ Spec (.of k) :=
    pullback.condition.symm
  let pC1 : curveSq k C ⟶ C := pullback.fst _ _
  let pC2 : curveSq k C ⟶ C := pullback.snd _ _
  have _ : Scheme.Hom.IsOver q1 (Spec (.of k)) := ⟨rfl⟩
  have _ : Scheme.Hom.IsOver q2 (Spec (.of k)) := ⟨hq2_over⟩
  -- Build inverse morphisms `α : C^{m+2} ⟶ P` and `β : P ⟶ C^{m+2}`.
  let α : curvePow k C (m + 2) ⟶ P :=
    pullback.lift
      (curvePowLift k C (fun j : Fin m ↦ curvePowProj k C (e j.castSucc.castSucc)))
      (curvePowPair k C b a)
      (by
        rw [comp_over_spec k]
        change _ = (curvePowPair k C b a ≫ pC1) ≫ (C ↘ Spec (.of k))
        rw [curvePowPair_fst, comp_over_spec k])
  let coordP : Fin (m + 2) → (P ⟶ C) :=
    Fin.lastCases (q2 ≫ pC2) (Fin.lastCases (q2 ≫ pC1) (fun j : Fin m ↦ q1 ≫ curvePowProj k C j))
  have hcoordP_i1 : coordP i₁ = q2 ≫ pC2 := by simp [coordP, i₁]
  have hcoordP_i0 : coordP i₀ = q2 ≫ pC1 := by simp [coordP, i₀]
  have hcoordP_r : ∀ r : Fin m, coordP r.castSucc.castSucc = q1 ≫ curvePowProj k C r :=
    fun r ↦ by simp [coordP]
  have _ : ∀ i, Scheme.Hom.IsOver (coordP i) (Spec (.of k)) := fun i ↦ by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [show Fin.last (m + 1) = i₁ from rfl, hcoordP_i1]; infer_instance
    · refine Fin.lastCases ?_ (fun r ↦ ?_) j
      · rw [show (Fin.last m).castSucc = i₀ from rfl, hcoordP_i0]; infer_instance
      · rw [hcoordP_r r]; infer_instance
  let β : P ⟶ curvePow k C (m + 2) := curvePowLift k C (fun c ↦ coordP (e.symm c))
  have hαβ : α ≫ β = 𝟙 (curvePow k C (m + 2)) := by
    have _ : Scheme.Hom.IsOver α (Spec (.of k)) := ⟨by
      change pullback.lift _ _ _ ≫ (q1 ≫ _) = _
      rw [← Category.assoc, pullback.lift_fst, comp_over_spec k]⟩
    refine curvePow_hom_ext k C fun c ↦ ?_
    rw [Category.assoc, Category.id_comp, curvePowLift_comp_proj]
    generalize hidx : e.symm c = idx
    have hc : c = e idx := by rw [← hidx, Equiv.apply_symm_apply]
    subst hc
    refine Fin.lastCases ?_ (fun j ↦ ?_) idx
    · rw [show Fin.last (m + 1) = i₁ from rfl, hcoordP_i1, ← Category.assoc, pullback.lift_snd,
        curvePowPair_snd, he1]
    · refine Fin.lastCases ?_ (fun r ↦ ?_) j
      · rw [show (Fin.last m).castSucc = i₀ from rfl, hcoordP_i0, ← Category.assoc,
          pullback.lift_snd, curvePowPair_fst, he0]
      · rw [hcoordP_r r, ← Category.assoc, pullback.lift_fst, curvePowLift_comp_proj]
  have hβα : β ≫ α = 𝟙 P := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.id_comp, pullback.lift_fst]
      refine curvePow_hom_ext k C fun r ↦ ?_
      rw [Category.assoc, curvePowLift_comp_proj, curvePowLift_comp_proj, Equiv.symm_apply_apply,
        hcoordP_r r]
    · rw [Category.assoc, Category.id_comp, pullback.lift_snd]
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, curvePowPair_fst, curvePowLift_comp_proj, ← he0,
          Equiv.symm_apply_apply, hcoordP_i0]
      · rw [Category.assoc, curvePowPair_snd, curvePowLift_comp_proj, ← he1,
          Equiv.symm_apply_apply, hcoordP_i1]
  have _ : IsIso α := ⟨β, hαβ, hβα⟩
  have hfac : curvePowPair k C b a = α ≫ q2 := (pullback.lift_snd _ _ _).symm
  have _ : Flat (curvePow k C m ↘ Spec (.of k)) := flat_over_spec_field k (curvePow k C m)
  have _ : Flat q2 :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback _ _) inferInstance
  rw [hfac]
  infer_instance

/-- The diagonal ideal sheaf `I_{Δ_{b,a}}` on `C^n`, obtained by pulling back `Δ.ker` along
`curvePowPair b a`. -/
def diagIdeal {n : ℕ} (b a : Fin n) : (curvePow k C n).IdealSheafData :=
  (curveDiag k C).ker.comap (curvePowPair k C b a)

/-- For distinct `b ≠ a` on a smooth proper curve `C`, the diagonal ideal sheaf `diagIdeal b a` is
an effective Cartier divisor on `C^n`. -/
theorem isEffectiveCartier_diagIdeal [IsProper (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] {n : ℕ} {b a : Fin n} (hne : b ≠ a) :
    (diagIdeal k C b a).IsEffectiveCartier := by
  have _ : Flat (curvePowPair k C b a) := flat_curvePowPair k C hne
  have hΔ := (pullback_diagonal_ker_eq_relativeDifferentials k
    (IsPullback.of_hasPullback (C ↘ Spec (.of k)) (C ↘ Spec (.of k)))
    (curveDiag k C) (curveDiag_fst k C) (curveDiag_snd k C)).2.1
  exact hΔ.comap (curvePowPair k C b a)

/-- The line-bundle class `[I_{Δ_{b,a}}] = [𝒪(-Δ_{b,a})]` on `C^n` for `b ≠ a`. -/
def diagClassPic [IsProper (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] {n : ℕ} (b a : Fin n) (hne : b ≠ a) :
    LineBundleClass (curvePow k C n) :=
  LineBundleClass.mk (isEffectiveCartier_diagIdeal k C hne).toInvertibleSheaf

/-- Unfolding lemma for `diagClassPic`. -/
theorem diagClassPic_eq [IsProper (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] {n : ℕ} (b a : Fin n) (hne : b ≠ a) :
    diagClassPic k C b a hne =
      LineBundleClass.mk (isEffectiveCartier_diagIdeal k C hne).toInvertibleSheaf := by
  unfold diagClassPic
  rfl

/-- Symmetry of the diagonal ideal sheaf `diagIdeal b a = diagIdeal a b`. -/
theorem diagIdeal_symm [IsSeparated (C ↘ Spec (.of k))] {n : ℕ} (b a : Fin n) :
    diagIdeal k C b a = diagIdeal k C a b := by
  let sw : curveSq k C ≅ curveSq k C := pullbackSymmetry (C ↘ Spec (.of k)) (C ↘ Spec (.of k))
  have hΔsw : curveDiag k C ≫ sw.hom = curveDiag k C := by
    refine pullback.hom_ext ?_ ?_ <;> simp [sw, curveDiag]
  have hpair : curvePowPair k C b a ≫ sw.hom = curvePowPair k C a b := by
    refine pullback.hom_ext ?_ ?_ <;> simp [sw, curvePowPair]
  have hker : (curveDiag k C).ker.comap sw.hom = (curveDiag k C).ker := by
    have hsq : IsPullback (curveDiag k C) (𝟙 C) sw.hom (curveDiag k C) :=
      (IsPullback.of_horiz_isIso_mono (fst := 𝟙 C) (snd := curveDiag k C)
        (f := curveDiag k C) (g := sw.hom) ⟨by simp [hΔsw]⟩).flip
    have _ : IsSeparated (pullback.fst (C ↘ Spec (.of k)) (C ↘ Spec (.of k))) :=
      MorphismProperty.of_isPullback
        (IsPullback.of_hasPullback (C ↘ Spec (.of k)) (C ↘ Spec (.of k))).flip inferInstance
    have _ : IsClosedImmersion (curveDiag k C) :=
      (curveDiag k C).isClosedImmersion_of_comp_eq_id (curveDiag_fst k C)
    exact (Scheme.IdealSheafData.ker_eq_comap_of_isPullback (curveDiag k C) hsq).symm
  rw [diagIdeal, diagIdeal, ← hpair, Scheme.IdealSheafData.comap_comp, hker]

/-- Symmetry of `diagClassPic b a = diagClassPic a b`. -/
theorem diagClassPic_symm [IsProper (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] {n : ℕ} {b a : Fin n} (hne : b ≠ a) :
    diagClassPic k C b a hne = diagClassPic k C a b hne.symm :=
  LineBundleClass.mk_toInvertibleSheaf_congr _ _ (diagIdeal_symm k C b a)

/-- The diagonal closed immersion `C^n ⟶ C^{n+1}` duplicating coordinate `b₀` into `a₀`. -/
def diagImm {n : ℕ} (b₀ a₀ : Fin (n + 1)) (hba : b₀ < a₀) :
    curvePow k C n ⟶ curvePow k C (n + 1) :=
  curvePowLift k C (fun c : Fin (n + 1) ↦ curvePowProj k C (mergeIdx b₀ a₀ hba c))

instance instIsOverDiagImm {n : ℕ} (b₀ a₀ : Fin (n + 1)) (hba : b₀ < a₀) :
    Scheme.Hom.IsOver (diagImm k C b₀ a₀ hba) (Spec (.of k)) := by
  unfold diagImm
  infer_instance

@[simp, reassoc]
theorem diagImm_comp_proj {n : ℕ} (b₀ a₀ : Fin (n + 1)) (hba : b₀ < a₀) (c : Fin (n + 1)) :
    diagImm k C b₀ a₀ hba ≫ curvePowProj k C c =
      curvePowProj k C (mergeIdx b₀ a₀ hba c) :=
  curvePowLift_comp_proj k C _ c

@[reassoc]
theorem diagImm_comp_pair {n : ℕ} (b₀ a₀ : Fin (n + 1)) (hba : b₀ < a₀) (b a : Fin (n + 1)) :
    diagImm k C b₀ a₀ hba ≫ curvePowPair k C b a =
      curvePowPair k C (mergeIdx b₀ a₀ hba b) (mergeIdx b₀ a₀ hba a) := by
  refine pullback.hom_ext ?_ ?_ <;>
    simp [Category.assoc, curvePowPair_fst, curvePowPair_snd]

@[reassoc]
theorem diagImm_comp_pair_self {n : ℕ} (b₀ a₀ : Fin (n + 1)) (hba : b₀ < a₀) :
    diagImm k C b₀ a₀ hba ≫ curvePowPair k C b₀ a₀ =
      curvePowProj k C ⟨b₀.1, by omega⟩ ≫ curveDiag k C := by
  refine pullback.hom_ext ?_ ?_ <;>
    simp [Category.assoc, curvePowPair_fst, curvePowPair_snd, mergeIdx_left, mergeIdx_right]

/-- The diagonal immersion `C^n ⟶ C^{n+1}` is the base change of `Δ : C ⟶ C ×_k C` along
`curvePowPair b₀ a₀`. -/
theorem isPullback_diagImm {n : ℕ} (b₀ a₀ : Fin (n + 1)) (hba : b₀ < a₀) :
    IsPullback (diagImm k C b₀ a₀ hba) (curvePowProj k C ⟨b₀.1, by omega⟩)
      (curvePowPair k C b₀ a₀) (curveDiag k C) := by
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux'
    (PullbackCone.mk (diagImm k C b₀ a₀ hba) (curvePowProj k C ⟨b₀.1, by omega⟩)
      (diagImm_comp_pair_self k C b₀ a₀ hba)) fun s ↦ ?_)
  let _ : Scheme.Over s.pt (Spec (.of k)) := ⟨s.snd ≫ (C ↘ Spec (.of k))⟩
  have hfst_eq : s.fst ≫ curvePowProj k C b₀ = s.snd := by
    have h := congrArg (· ≫ pullback.fst (C ↘ Spec (.of k)) (C ↘ Spec (.of k))) s.condition
    simpa [Category.assoc, curvePowPair_fst, curveDiag_fst] using h
  have hsnd_eq : s.fst ≫ curvePowProj k C a₀ = s.snd := by
    have h := congrArg (· ≫ pullback.snd (C ↘ Spec (.of k)) (C ↘ Spec (.of k))) s.condition
    simpa [Category.assoc, curvePowPair_snd, curveDiag_snd] using h
  have _ : Scheme.Hom.IsOver s.fst (Spec (.of k)) := ⟨by
    rw [← comp_over_spec k (curvePowProj k C b₀), ← Category.assoc, hfst_eq]; rfl⟩
  have _ : ∀ i : Fin n, Scheme.Hom.IsOver (s.fst ≫ curvePowProj k C (a₀.succAbove i))
      (Spec (.of k)) := fun _ ↦ inferInstance
  let liftM : s.pt ⟶ curvePow k C n :=
    curvePowLift k C (fun i : Fin n ↦ s.fst ≫ curvePowProj k C (a₀.succAbove i))
  have hb' : a₀.succAbove ⟨b₀.1, by omega⟩ = b₀ := by
    rw [Fin.succAbove_of_castSucc_lt a₀ ⟨b₀.1, by omega⟩ hba]
    exact Fin.ext rfl
  refine ⟨liftM, ?_, ?_, fun {m} hm1 _ ↦ ?_⟩
  · change liftM ≫ diagImm k C b₀ a₀ hba = s.fst
    refine curvePow_hom_ext k C fun c ↦ ?_
    rw [Category.assoc, diagImm_comp_proj, curvePowLift_comp_proj]
    by_cases hca : c = a₀
    · subst hca
      rw [mergeIdx_right, hb', hfst_eq, hsnd_eq]
    · rw [succAbove_mergeIdx b₀ a₀ hba hca]
  · change liftM ≫ curvePowProj k C ⟨b₀.1, by omega⟩ = s.snd
    rw [curvePowLift_comp_proj, hb', hfst_eq]
  · let m' : s.pt ⟶ curvePow k C n := m
    have hm1' : m' ≫ diagImm k C b₀ a₀ hba = s.fst := hm1
    have _ : Scheme.Hom.IsOver m' (Spec (.of k)) := ⟨by
      rw [← comp_over_spec k (diagImm k C b₀ a₀ hba), ← Category.assoc, hm1',
        comp_over_spec k s.fst]⟩
    refine curvePow_hom_ext k C (g₁ := m') (g₂ := liftM) fun i ↦ ?_
    rw [curvePowLift_comp_proj]
    conv_lhs => rw [← mergeIdx_succAbove b₀ a₀ hba i, ← diagImm_comp_proj, ← Category.assoc, hm1']

/-- The kernel ideal sheaf of `diagImm k C b₀ a₀ hba` equals `diagIdeal k C b₀ a₀`. -/
theorem ker_diagImm [IsSeparated (C ↘ Spec (.of k))] {n : ℕ} (b₀ a₀ : Fin (n + 1))
    (hba : b₀ < a₀) :
    (diagImm k C b₀ a₀ hba).ker = diagIdeal k C b₀ a₀ := by
  have _ : IsSeparated (pullback.fst (C ↘ Spec (.of k)) (C ↘ Spec (.of k))) :=
    MorphismProperty.of_isPullback
      (IsPullback.of_hasPullback (C ↘ Spec (.of k)) (C ↘ Spec (.of k))).flip inferInstance
  have _ : IsClosedImmersion (curveDiag k C) :=
    (curveDiag k C).isClosedImmersion_of_comp_eq_id (curveDiag_fst k C)
  exact Scheme.IdealSheafData.ker_eq_comap_of_isPullback (curveDiag k C)
    (isPullback_diagImm k C b₀ a₀ hba)

/-- Pullback of `diagClassPic b₀ a₀` along `diagImm b₀ a₀` is the pullback of `[Ω_{C/k}]` along
the `b₀`-th projection. -/
theorem pullback_diagImm_diagClassPic_self [IsProper (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    {n : ℕ} (b₀ a₀ : Fin (n + 1)) (hba : b₀ < a₀) :
    LineBundleClass.pullback (diagImm k C b₀ a₀ hba) (diagClassPic k C b₀ a₀ hba.ne) =
      LineBundleClass.pullback (curvePowProj k C ⟨b₀.1, by omega⟩)
        (LineBundleClass.mk (InvertibleSheaf.relativeDifferentials k C)) := by
  have hΔ_all := pullback_diagonal_ker_eq_relativeDifferentials k
    (IsPullback.of_hasPullback (C ↘ Spec (.of k)) (C ↘ Spec (.of k)))
    (curveDiag k C) (curveDiag_fst k C) (curveDiag_snd k C)
  have hΔ := hΔ_all.2.1
  have hpb1 : diagClassPic k C b₀ a₀ hba.ne =
      LineBundleClass.pullback (curvePowPair k C b₀ a₀) (LineBundleClass.mk hΔ.toInvertibleSheaf) :=
    (hΔ.pullback_mk_toInvertibleSheaf (isEffectiveCartier_diagIdeal k C hba.ne)).symm
  rw [hpb1, LineBundleClass.pullback_comp, diagImm_comp_pair_self,
    ← LineBundleClass.pullback_comp, hΔ_all.2.2 hΔ]

/-- Pullback of `diagClassPic b a` (for `(b, a) ≠ (b₀, a₀)`) along `diagImm b₀ a₀` is the merged
diagonal class `diagClassPic (mergeIdx b) (mergeIdx a)`. -/
theorem pullback_diagImm_diagClassPic_other [IsProper (C ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
    {n : ℕ} (b₀ a₀ : Fin (n + 1)) (hba : b₀ < a₀) {b a : Fin (n + 1)} (hlt : b < a)
    (hne : (b, a) ≠ (b₀, a₀)) :
    LineBundleClass.pullback (diagImm k C b₀ a₀ hba) (diagClassPic k C b a hlt.ne) =
      diagClassPic k C (mergeIdx b₀ a₀ hba b) (mergeIdx b₀ a₀ hba a)
        (mergeIdx_ne_of_lt_of_ne hba hlt hne) := by
  have hcomap : (diagIdeal k C b a).comap (diagImm k C b₀ a₀ hba) =
      diagIdeal k C (mergeIdx b₀ a₀ hba b) (mergeIdx b₀ a₀ hba a) := by
    rw [diagIdeal, diagIdeal, ← Scheme.IdealSheafData.comap_comp, diagImm_comp_pair]
  have hI' : ((diagIdeal k C b a).comap (diagImm k C b₀ a₀ hba)).IsEffectiveCartier := by
    rw [hcomap]
    exact isEffectiveCartier_diagIdeal k C (mergeIdx_ne_of_lt_of_ne hba hlt hne)
  exact ((isEffectiveCartier_diagIdeal k C hlt.ne).pullback_mk_toInvertibleSheaf hI').trans
    (LineBundleClass.mk_toInvertibleSheaf_congr _ _ hcomap)

end CurvePow

/-! ### 2. Diagonal-Twisted Line Bundles and `diagIntegral` Comparison -/

section DiagTwist

variable (k : Type u) [Field k] (C : Scheme.{u}) [Scheme.Over C (Spec (.of k))]
  [IsProper (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [ConnectedSpace C]

private lemma pullback_prod {X Y : Scheme.{u}} (f : X ⟶ Y) {ι : Type*} (s : Finset ι)
    (a : ι → LineBundleClass Y) :
    LineBundleClass.pullback f (∏ i ∈ s, a i) = ∏ i ∈ s, LineBundleClass.pullback f (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LineBundleClass.pullback_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, LineBundleClass.pullback_mul, ih]

private lemma pullback_pow {X Y : Scheme.{u}} (f : X ⟶ Y) (a : LineBundleClass Y) (m : ℕ) :
    LineBundleClass.pullback f (a ^ m) = LineBundleClass.pullback f a ^ m := by
  induction m with
  | zero => simp [LineBundleClass.pullback_one]
  | succ m ih => rw [pow_succ, pow_succ, LineBundleClass.pullback_mul, ih]

private lemma diagIntegral_of_zero_t (g n : ℕ) (deg : Fin n → ℤ)
    (t : Fin n → Fin n → ℕ) (ht : ∀ b a : Fin n, b < a → t b a = 0) :
    EvenCohom.diagIntegral g n deg t = ∏ a : Fin n, ((deg a : ℚ) + 1 - (g : ℚ)) := by
  have heq : EvenCohom.diagClass g n deg t = EvenCohom.diagClass g n deg (fun _ _ ↦ 0) := by
    rw [EvenCohom.diagClass_eq, EvenCohom.diagClass_eq]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with h
    · rw [ht b a h]
    · rfl
  change EvenCohom.integral (EvenCohom.expNilp (EvenCohom.diagClass g n deg t) *
    EvenCohom.todd g n) = _
  rw [heq]
  exact EvenCohom.diagIntegral_zero_t g n deg

/-- The diagonal-twisted line-bundle class
`∏ c, pr_c^* (L c) ⊗ ∏_{b < a} [I_{Δ_{b,a}}]^{t b a}` on `C^n`. -/
def diagTwist {n : ℕ} (L : Fin n → LineBundleClass C) (t : Fin n → Fin n → ℕ) :
    LineBundleClass (curvePow k C n) :=
  (∏ c : Fin n, LineBundleClass.pullback (curvePowProj k C c) (L c)) *
    ∏ b : Fin n, ∏ a : Fin n,
      if h : b < a then diagClassPic k C b a h.ne ^ t b a else 1

omit [ConnectedSpace C] in
/-- Definitional expansion of `diagTwist`. -/
lemma diagTwist_def {n : ℕ} (L : Fin n → LineBundleClass C) (t : Fin n → Fin n → ℕ) :
    diagTwist k C L t =
      (∏ c : Fin n, LineBundleClass.pullback (curvePowProj k C c) (L c)) *
        ∏ b : Fin n, ∏ a : Fin n,
          if h : b < a then diagClassPic k C b a h.ne ^ t b a else 1 := by rfl

omit [ConnectedSpace C] in
/-- Pullback of `diagTwist L t'` along `diagImm b₀ a₀` is
`diagTwist L_res (EvenCohom.restrictMult t')` with explicitly described restricted line bundles
`L_res`. -/
private lemma pullback_diagImm_diagTwist {n : ℕ} (b₀ a₀ : Fin (n + 1)) (hba : b₀ < a₀)
    (L : Fin (n + 1) → LineBundleClass C) (t' : Fin (n + 1) → Fin (n + 1) → ℕ) :
    let b' : Fin n := ⟨b₀.1, by omega⟩
    let ωC : LineBundleClass C := LineBundleClass.mk (InvertibleSheaf.relativeDifferentials k C)
    let Lres : Fin n → LineBundleClass C := fun j ↦
      if j = b' then L b₀ * L a₀ * ωC ^ t' b₀ a₀ else L (a₀.succAbove j)
    LineBundleClass.pullback (diagImm k C b₀ a₀ hba) (diagTwist k C L t') =
      diagTwist k C Lres (EvenCohom.restrictMult b₀ a₀ hba t') := by
  intro b' ωC Lres
  have hb'_succ : a₀.succAbove b' = b₀ := by
    rw [Fin.succAbove_of_castSucc_lt a₀ b' hba]
    exact Fin.ext rfl
  -- Expand the pullback across the two products.
  unfold diagTwist
  rw [LineBundleClass.pullback_mul, pullback_prod, pullback_prod]
  simp_rw [pullback_prod, LineBundleClass.pullback_comp, diagImm_comp_proj]
  -- 1. Evaluate the box-product part: `∏ c, pr_{mergeIdx c}^* (L c)`.
  have hbox : (∏ c : Fin (n + 1), LineBundleClass.pullback
        (curvePowProj k C (mergeIdx b₀ a₀ hba c)) (L c)) =
      LineBundleClass.pullback (curvePowProj k C b') (L b₀ * L a₀) *
        ∏ j ∈ Finset.univ.erase b',
          LineBundleClass.pullback (curvePowProj k C j) (L (a₀.succAbove j)) := by
    rw [Fin.prod_univ_succAbove _ a₀, mergeIdx_right]
    simp_rw [mergeIdx_succAbove]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b'), hb'_succ,
      LineBundleClass.pullback_mul]
    ac_rfl
  -- 2. Split the diagonal-twist product into `(b₀, a₀)` and the remaining pairs.
  have hdiag_term : ∀ b a : Fin (n + 1),
      LineBundleClass.pullback (diagImm k C b₀ a₀ hba)
        (if h : b < a then diagClassPic k C b a h.ne ^ t' b a else 1) =
      (if b = b₀ ∧ a = a₀ then
          LineBundleClass.pullback (curvePowProj k C b') (ωC ^ t' b₀ a₀)
        else 1) *
      (if h : b < a ∧ (b, a) ≠ (b₀, a₀) then
          diagClassPic k C (mergeIdx b₀ a₀ hba b) (mergeIdx b₀ a₀ hba a)
            (mergeIdx_ne_of_lt_of_ne hba h.1 h.2) ^ t' b a
        else 1) := by
    intro b a
    by_cases hpair : b = b₀ ∧ a = a₀
    · rcases hpair with ⟨rfl, rfl⟩
      simp only [hba, ↓reduceDIte, and_self, ↓reduceIte, ne_eq, not_true_eq_false, and_false,
        mul_one, pullback_pow, pullback_diagImm_diagClassPic_self]
      rfl
    · have hne : (b, a) ≠ (b₀, a₀) := fun h ↦
        hpair ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      simp only [hpair, ↓reduceIte, one_mul]
      by_cases hlt : b < a
      · rw [dite_eq_left_of_eq_true (eq_true hlt),
          dite_eq_left_of_eq_true (eq_true ⟨hlt, hne⟩), pullback_pow,
          pullback_diagImm_diagClassPic_other k C b₀ a₀ hba hlt hne]
      · simp [hlt, LineBundleClass.pullback_one]
  simp_rw [hdiag_term, Finset.prod_mul_distrib]
  have hself_prod :
      (∏ b : Fin (n + 1), ∏ a : Fin (n + 1),
        if b = b₀ ∧ a = a₀ then
          LineBundleClass.pullback (curvePowProj k C b') (ωC ^ t' b₀ a₀)
        else 1) =
      LineBundleClass.pullback (curvePowProj k C b') (ωC ^ t' b₀ a₀) := by
    rw [Finset.prod_eq_single b₀]
    · rw [Finset.prod_eq_single a₀]
      · simp
      · intro a _ ha; simp [ha]
      · intro ha; exact (ha (Finset.mem_univ a₀)).elim
    · intro b _ hb
      refine Finset.prod_eq_one fun a _ ↦ ?_
      simp [hb]
    · intro hb; exact (hb (Finset.mem_univ b₀)).elim
  rw [hself_prod]
  -- 3. Regroup the remaining diagonal pairs into `EvenCohom.restrictMult b₀ a₀ hba t'`.
  have hregroup :
      (∏ b : Fin (n + 1), ∏ a : Fin (n + 1),
        if h : b < a ∧ (b, a) ≠ (b₀, a₀) then
          diagClassPic k C (mergeIdx b₀ a₀ hba b) (mergeIdx b₀ a₀ hba a)
            (mergeIdx_ne_of_lt_of_ne hba h.1 h.2) ^ t' b a
        else 1) =
      ∏ i : Fin n, ∏ j : Fin n,
        if hij : i < j then
          diagClassPic k C i j hij.ne ^ EvenCohom.restrictMult b₀ a₀ hba t' i j
        else 1 := by
    have hrhs_expand : ∀ i j : Fin n,
        (if hij : i < j then
            diagClassPic k C i j hij.ne ^ EvenCohom.restrictMult b₀ a₀ hba t' i j
          else 1) =
        ∏ b : Fin (n + 1), ∏ a : Fin (n + 1),
          if h : i < j ∧ b < a ∧ min (mergeIdx b₀ a₀ hba b) (mergeIdx b₀ a₀ hba a) = i ∧
              max (mergeIdx b₀ a₀ hba b) (mergeIdx b₀ a₀ hba a) = j then
            diagClassPic k C i j h.1.ne ^ t' b a
          else 1 := by
      intro i j
      by_cases hij : i < j
      · simp only [hij, true_and, ↓reduceDIte, EvenCohom.restrictMult_eq]
        rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun b _ ↦ ?_
        rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        split_ifs <;> simp
      · simp only [hij, ↓reduceDIte]
        symm
        refine Finset.prod_eq_one fun b _ ↦ Finset.prod_eq_one fun a _ ↦ ?_
        exact dite_eq_right_of_eq_false (eq_false fun h ↦ h.1)
    rw [Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ hrhs_expand i j]
    conv_rhs =>
      arg 2; ext i; rw [Finset.prod_comm]
    conv_rhs => rw [Finset.prod_comm]
    conv_rhs =>
      arg 2; ext b; arg 2; ext i; rw [Finset.prod_comm]
    conv_rhs =>
      arg 2; ext b; rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun b _ ↦ Finset.prod_congr rfl fun a _ ↦ ?_
    set m₁ : Fin n := mergeIdx b₀ a₀ hba b
    set m₂ : Fin n := mergeIdx b₀ a₀ hba a
    by_cases hcond : b < a ∧ (b, a) ≠ (b₀, a₀)
    · have hne : m₁ ≠ m₂ := mergeIdx_ne_of_lt_of_ne hba hcond.1 hcond.2
      have hlt_mm : min m₁ m₂ < max m₁ m₂ := lt_of_le_of_ne min_le_max fun h ↦ by
        have h1 : m₁ ≤ m₂ := le_trans (h.symm ▸ le_max_left m₁ m₂) (min_le_right m₁ m₂)
        have h2 : m₂ ≤ m₁ := le_trans (h.symm ▸ le_max_right m₁ m₂) (min_le_left m₁ m₂)
        exact hne (le_antisymm h1 h2)
      have hpic_mm : diagClassPic k C m₁ m₂ hne =
          diagClassPic k C (min m₁ m₂) (max m₁ m₂) hlt_mm.ne := by
        rcases le_total m₁ m₂ with hle | hle
        · have hmin : min m₁ m₂ = m₁ := min_eq_left hle
          have hmax : max m₁ m₂ = m₂ := max_eq_right hle
          exact LineBundleClass.mk_toInvertibleSheaf_congr _ _ (by rw [hmin, hmax])
        · have hmin : min m₁ m₂ = m₂ := min_eq_right hle
          have hmax : max m₁ m₂ = m₁ := max_eq_left hle
          exact (diagClassPic_symm k C hne).trans
            (LineBundleClass.mk_toInvertibleSheaf_congr _ _ (by rw [hmin, hmax]))
      rw [dite_eq_left_of_eq_true (eq_true hcond), hpic_mm]
      symm
      rw [Finset.prod_eq_single (min m₁ m₂)]
      · rw [Finset.prod_eq_single (max m₁ m₂)]
        · exact dite_eq_left_of_eq_true (eq_true ⟨hlt_mm, hcond.1, rfl, rfl⟩)
        · intro j _ hj
          refine dite_eq_right_iff.mpr fun h ↦ (hj h.2.2.2.symm).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro i _ hi
        refine Finset.prod_eq_one fun j _ ↦ ?_
        refine dite_eq_right_iff.mpr fun h ↦ (hi h.2.2.1.symm).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [dite_eq_right_iff.mpr (fun h ↦ (hcond h).elim)]
      symm
      refine Finset.prod_eq_one fun i _ ↦ Finset.prod_eq_one fun j _ ↦ ?_
      refine dite_eq_right_iff.mpr fun h ↦ ?_
      rcases h with ⟨hij, hlt, hmin, hmax⟩
      have heq_pair : (b, a) = (b₀, a₀) := by
        by_contra hne_p
        exact hcond ⟨hlt, hne_p⟩
      rcases Prod.mk.inj heq_pair with ⟨rfl, rfl⟩
      have hm : mergeIdx b a hba b = mergeIdx b a hba a := by
        simp [mergeIdx_left, mergeIdx_right]
      rw [hm, min_self] at hmin
      rw [hm, max_self] at hmax
      rw [← hmin, ← hmax] at hij
      exact (lt_irrefl _ hij).elim
  -- 4. Reassemble the box product for `Lres`.
  have hbox_res : (∏ j : Fin n, LineBundleClass.pullback (curvePowProj k C j) (Lres j)) =
      LineBundleClass.pullback (curvePowProj k C b') (L b₀ * L a₀) *
        LineBundleClass.pullback (curvePowProj k C b') (ωC ^ t' b₀ a₀) *
        ∏ j ∈ Finset.univ.erase b',
          LineBundleClass.pullback (curvePowProj k C j) (L (a₀.succAbove j)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b')]
    have h1 : Lres b' = (L b₀ * L a₀) * ωC ^ t' b₀ a₀ := by simp [Lres]
    rw [h1, LineBundleClass.pullback_mul]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hne : j ≠ b' := (Finset.mem_erase.mp hj).1
    simp [Lres, hne]
  rw [hbox, hregroup, hbox_res]
  ac_rfl

/-- **Main geometric–algebraic comparison on `C^n`.** For a connected smooth proper curve `C` of
genus `g` over `k` with `χ(𝒪_C) = 1 - g` and `deg(Ω_{C/k}) = 2g - 2`, every diagonal-twisted line
bundle `diagTwist k C L t` on `C^n` has finite eventually vanishing cohomology and its Euler
characteristic equals `EvenCohom.diagIntegral g n (fun c ↦ (L c).eulerDegree k) t`. -/
theorem hasFiniteCohomClass_and_eulerCharClass_diagTwist (g : ℕ)
    (hχC : eulerChar k (𝟙_ C.Modules) = 1 - (g : ℤ))
    (hωC : (InvertibleSheaf.relativeDifferentials k C).eulerDegree k = 2 * (g : ℤ) - 2) :
    ∀ (n : ℕ) (L : Fin n → LineBundleClass C) (t : Fin n → Fin n → ℕ),
      HasFiniteCohomClass k (diagTwist k C L t) ∧
        (eulerCharClass k (diagTwist k C L t) : ℚ) =
          EvenCohom.diagIntegral g n (fun c ↦ LineBundleClass.eulerDegree k (L c)) t := by
  intro n
  induction n with
  | zero =>
    intro L t
    have htw : diagTwist k C L t = 1 := by
      simp [diagTwist]
    rw [htw, hasFiniteCohomClass_one, eulerCharClass_one,
      diagIntegral_of_zero_t g 0 _ t (fun b ↦ Fin.elim0 b)]
    have _ : IsFinite (curvePow k C 0 ↘ Spec (.of k)) :=
      inferInstanceAs (IsFinite (𝟙 (Spec (.of k))))
    have ⟨hfin0, hchi0⟩ := hasFiniteCohom_and_eulerChar_of_isFinite k (D := curvePow k C 0) default
    have hrank1 : (curvePow k C 0 ↘ Spec (.of k)).finrank default = 1 :=
      congrFun (Scheme.Hom.finrank_eq_one_of_isIso (𝟙 (Spec (.of k)))) default
    rw [hrank1] at hchi0
    exact ⟨hfin0, by simp [hchi0]⟩
  | succ n ihn =>
    -- Inner induction on the total diagonal multiplicity `M = ∑_{b < a} t b a`.
    suffices hM : ∀ (M : ℕ) (L : Fin (n + 1) → LineBundleClass C)
        (t : Fin (n + 1) → Fin (n + 1) → ℕ),
        (∑ b : Fin (n + 1), ∑ a : Fin (n + 1), if b < a then t b a else 0) = M →
        HasFiniteCohomClass k (diagTwist k C L t) ∧
          (eulerCharClass k (diagTwist k C L t) : ℚ) =
            EvenCohom.diagIntegral g (n + 1) (fun c ↦ LineBundleClass.eulerDegree k (L c)) t from
      fun L t ↦ hM _ L t rfl
    intro M
    induction M with
    | zero =>
      intro L t ht0
      have hzero : ∀ b a : Fin (n + 1), b < a → t b a = 0 := by
        intro b a hba
        have hb : (∑ a' : Fin (n + 1), if b < a' then t b a' else 0) = 0 :=
          Finset.sum_eq_zero_iff.mp ht0 b (Finset.mem_univ b)
        have ha : (if b < a then t b a else 0) = 0 :=
          Finset.sum_eq_zero_iff.mp hb a (Finset.mem_univ a)
        simpa [hba] using ha
      have htw_eq : diagTwist k C L t =
          LineBundleClass.pullback (curvePowFst k C n)
            (diagTwist k C (fun i : Fin n ↦ L i.castSucc) (fun _ _ ↦ 0)) *
          LineBundleClass.pullback (curvePowSnd k C n) (L (Fin.last n)) := by
        have hdiag1 : (∏ b : Fin (n + 1), ∏ a : Fin (n + 1),
            if h : b < a then diagClassPic k C b a h.ne ^ t b a else 1) = 1 := by
          refine Finset.prod_eq_one fun b _ ↦ Finset.prod_eq_one fun a _ ↦ ?_
          by_cases h : b < a
          · simp [h, hzero b a h]
          · simp [h]
        have hdiag0 : (∏ b : Fin n, ∏ a : Fin n,
            if h : b < a then diagClassPic k C b a h.ne ^ (0 : ℕ) else 1) = 1 := by
          refine Finset.prod_eq_one fun b _ ↦ Finset.prod_eq_one fun a _ ↦ ?_
          split_ifs <;> simp
        unfold diagTwist
        rw [hdiag1, hdiag0, mul_one, mul_one, Fin.prod_univ_castSucc, curvePowProj_last,
          pullback_prod]
        simp_rw [curvePowProj_castSucc, ← LineBundleClass.pullback_comp]
      have ⟨_, _⟩ := compactSpace_and_isAffineHom_diagonal_of_isProper k (curvePow k C n)
      have ⟨hfin_prev, hchi_prev⟩ := ihn (fun i : Fin n ↦ L i.castSucc) (fun _ _ ↦ 0)
      have hkun := hasFiniteCohomClass_and_eulerCharClass_boxTensor k
        (isPullback_curvePow k C n) _ hfin_prev (L (Fin.last n))
      rw [htw_eq]
      refine ⟨hkun.1, ?_⟩
      rw [hkun.2, Int.cast_mul, hchi_prev,
        (hasFiniteCohomClass_and_eulerCharClass_curve k (L (Fin.last n))).2, hχC,
        EvenCohom.diagIntegral_zero_t g n _,
        diagIntegral_of_zero_t g (n + 1) _ t hzero,
        Fin.prod_univ_castSucc]
      push_cast
      ring
    | succ m ihm =>
      intro L t hsum
      -- Find a pair `(b₀, a₀)` with `b₀ < a₀` and `t b₀ a₀ ≥ 1`.
      have hex : ∃ b₀ a₀ : Fin (n + 1), b₀ < a₀ ∧ 0 < t b₀ a₀ := by
        by_contra hall
        push Not at hall
        have h0 : (∑ b : Fin (n + 1), ∑ a : Fin (n + 1), if b < a then t b a else 0) = 0 := by
          refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
          split_ifs with h
          · exact Nat.eq_zero_of_le_zero (hall b a h)
          · rfl
        omega
      obtain ⟨b₀, a₀, hba, hpos⟩ := hex
      let t' : Fin (n + 1) → Fin (n + 1) → ℕ := fun b a ↦
        if b = b₀ ∧ a = a₀ then t b₀ a₀ - 1 else t b a
      have hstep : t b₀ a₀ = t' b₀ a₀ + 1 := by
        simp only [t', and_self, ↓reduceIte]
        omega
      have hother : ∀ b a : Fin (n + 1), (b, a) ≠ (b₀, a₀) → t b a = t' b a := fun b a hne ↦ by
        have hnot : ¬ (b = b₀ ∧ a = a₀) := fun ⟨hb, ha⟩ ↦ hne (Prod.ext hb ha)
        simp [t', hnot]
      have hsum' : (∑ b : Fin (n + 1), ∑ a : Fin (n + 1), if b < a then t' b a else 0) = m := by
        have hdiff : (∑ b : Fin (n + 1), ∑ a : Fin (n + 1), if b < a then t b a else 0) =
            (∑ b : Fin (n + 1), ∑ a : Fin (n + 1), if b < a then t' b a else 0) + 1 := by
          have hterm : ∀ b a : Fin (n + 1),
              (if b < a then t b a else 0) =
                (if b < a then t' b a else 0) + (if b = b₀ ∧ a = a₀ then 1 else 0) := by
            intro b a
            by_cases hp : b = b₀ ∧ a = a₀
            · rcases hp with ⟨rfl, rfl⟩
              simp [hba, hstep]
            · have hne : (b, a) ≠ (b₀, a₀) := fun h ↦
                hp ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
              simp [hp, hother b a hne]
          simp_rw [hterm, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single b₀]
          · rw [Finset.sum_eq_single a₀]
            · simp
            · intro a _ ha; simp [ha]
            · intro ha; exact (ha (Finset.mem_univ a₀)).elim
          · intro b _ hb
            refine Finset.sum_eq_zero fun a _ ↦ ?_
            simp [hb]
          · intro hb; exact (hb (Finset.mem_univ b₀)).elim
        omega
      -- Factor out one copy of `diagClassPic b₀ a₀`.
      have hfactor : diagTwist k C L t = diagTwist k C L t' * diagClassPic k C b₀ a₀ hba.ne := by
        unfold diagTwist
        rw [mul_assoc]
        congr 1
        have hterm : ∀ b a : Fin (n + 1),
            (if h : b < a then diagClassPic k C b a h.ne ^ t b a else 1) =
            (if h : b < a then diagClassPic k C b a h.ne ^ t' b a else 1) *
              (if b = b₀ ∧ a = a₀ then diagClassPic k C b₀ a₀ hba.ne else 1) := by
          intro b a
          by_cases hp : b = b₀ ∧ a = a₀
          · rcases hp with ⟨rfl, rfl⟩
            simp [hba, hstep, pow_succ]
          · have hne : (b, a) ≠ (b₀, a₀) := fun h ↦
              hp ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
            simp only [hp, ↓reduceIte, mul_one]
            by_cases hlt : b < a
            · simp [hlt, hother b a hne]
            · simp [hlt]
        simp_rw [hterm, Finset.prod_mul_distrib]
        congr 1
        rw [Finset.prod_eq_single b₀]
        · rw [Finset.prod_eq_single a₀]
          · simp
          · intro a _ ha; simp [ha]
          · intro ha; exact (ha (Finset.mem_univ a₀)).elim
        · intro b _ hb
          refine Finset.prod_eq_one fun a _ ↦ ?_
          simp [hb]
        · intro hb; exact (hb (Finset.mem_univ b₀)).elim
      -- Identify `diagIdeal b₀ a₀` as `(diagImm b₀ a₀ hba).ker`.
      have hΔ_cl := (pullback_diagonal_ker_eq_relativeDifferentials k
        (IsPullback.of_hasPullback (C ↘ Spec (.of k)) (C ↘ Spec (.of k)))
        (curveDiag k C) (curveDiag_fst k C) (curveDiag_snd k C)).1
      have hsq := isPullback_diagImm k C b₀ a₀ hba
      have _ : IsClosedImmersion (diagImm k C b₀ a₀ hba) :=
        MorphismProperty.of_isPullback hsq.flip inferInstance
      have hker : (diagImm k C b₀ a₀ hba).ker = diagIdeal k C b₀ a₀ :=
        Scheme.IdealSheafData.ker_eq_comap_of_isPullback (curveDiag k C) hsq
      have hker_cart : (diagImm k C b₀ a₀ hba).ker.IsEffectiveCartier :=
        hker.symm ▸ isEffectiveCartier_diagIdeal k C hba.ne
      have hclass_ker : diagClassPic k C b₀ a₀ hba.ne =
          LineBundleClass.mk hker_cart.toInvertibleSheaf :=
        LineBundleClass.mk_toInvertibleSheaf_congr _ _ hker.symm
      -- Apply the induction hypotheses to `diagTwist L t'` and its pullback along `diagImm`.
      have ⟨hfin_t', hchi_t'⟩ := ihm L t' hsum'
      let b' : Fin n := ⟨b₀.1, by omega⟩
      let ωC : LineBundleClass C :=
        LineBundleClass.mk (InvertibleSheaf.relativeDifferentials k C)
      let Lres : Fin n → LineBundleClass C := fun j ↦
        if j = b' then L b₀ * L a₀ * ωC ^ t' b₀ a₀ else L (a₀.succAbove j)
      have hpb_tw : LineBundleClass.pullback (diagImm k C b₀ a₀ hba) (diagTwist k C L t') =
          diagTwist k C Lres (EvenCohom.restrictMult b₀ a₀ hba t') :=
        pullback_diagImm_diagTwist k C b₀ a₀ hba L t'
      have ⟨hfin_res, hchi_res⟩ := ihn Lres (EvenCohom.restrictMult b₀ a₀ hba t')
      have hdeg_res : (fun j : Fin n ↦ LineBundleClass.eulerDegree k (Lres j)) =
          EvenCohom.restrictDeg g b₀ a₀ hba (fun c ↦ LineBundleClass.eulerDegree k (L c)) t' := by
        funext j
        by_cases hj : j = b'
        · subst hj
          have hpow : ∀ r : ℕ, LineBundleClass.eulerDegree k (ωC ^ r) =
              (r : ℤ) * (2 * (g : ℤ) - 2) := by
            intro r
            induction r with
            | zero => simp [LineBundleClass.eulerDegree_one]
            | succ r ih =>
              rw [pow_succ, LineBundleClass.eulerDegree_mul_of_smooth, ih,
                LineBundleClass.eulerDegree_mk, hωC]
              push_cast
              ring
          simp only [Lres, EvenCohom.restrictDeg_eq, b', ↓reduceIte,
            LineBundleClass.eulerDegree_mul_of_smooth, hpow]
        · simp [Lres, EvenCohom.restrictDeg_eq, b', hj]
      have hsub : HasFiniteCohomClass k
          (LineBundleClass.pullback (diagImm k C b₀ a₀ hba) (diagTwist k C L t')) :=
        hpb_tw ▸ hfin_res
      have ⟨hiff, hchi⟩ := hasFiniteCohomClass_iff_and_eulerCharClass_mul_ker k
        (diagImm k C b₀ a₀ hba) hker_cart (diagTwist k C L t') hsub
      rw [hfactor, hclass_ker]
      refine ⟨hiff.mpr hfin_t', ?_⟩
      rw [hchi hfin_t', hpb_tw, Int.cast_sub, hchi_t', hchi_res, hdeg_res,
        EvenCohom.diagIntegral_step g b₀ a₀ hba _ t t' hstep hother]

end DiagTwist

end AlgebraicGeometry
