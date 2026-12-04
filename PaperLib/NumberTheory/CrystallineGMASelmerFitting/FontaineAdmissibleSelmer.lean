module

public import PaperLib.NumberTheory.CrystallineGMASelmerFitting.OrdinaryFiltrationSelmer
public import Mathlib.Algebra.Ring.Action.ConjAct
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Fontaine Period-Admissible Exact Categories

This module develops Fontaine's Dieudonné functor `fontaineDieudonne B ρ = (B ⊗_F V)^G`,
proves Artin–Fontaine comparison injectivity and the dimension bound
`dim_{B^G} D_B(ρ) ≤ dim_F V`, defines `IsPeriodAdmissible B ρ`, proves that `B`-admissible
representations form a closed exact category `periodAdmissibleCategory`, and provides a concrete
sharpness witness over `ℚ`, strictly under standard Lean axioms.

## Main declarations

* `periodFixedField`, `periodElemLin`, `periodDiagLin`, `fontaineDieudonne`,
  `fontaineComparisonMap`, `injective_fontaineComparisonMap`, `finiteDimensional_fontaineDieudonne`,
  `finrank_fontaineDieudonne_le`, `IsPeriodAdmissible`, `isPeriodAdmissible_trivial`,
  `exists_not_isPeriodAdmissible`: self-contained Fontaine Dieudonné functor and `B`-admissibility.
* `periodAdmissibleCategory`, `periodAdmissibleCategory_mem_def`,
  `periodAdmissibleCategory_mem_iff`: Fontaine's exact category of `B`-admissible representations.
* `exists_periodAdmissibleCategory_rat_witness`: non-vacuity and sharpness witness over `ℚ`.
-/

public section

namespace NumberTheory.CrystallineGMASelmerFitting

open NumberTheory
open scoped TensorProduct

/-! ### Section 1: Fontaine Dieudonné Functor and Period-Admissibility -/

section FontaineDieudonne
variable (G F B : Type*) [Group G] [Field F] [Field B] [Algebra F B]
  [MulSemiringAction G B] [SMulCommClass G F B]

/-- The fixed intermediate field `E = B^G ⊆ B` of a period field `B` over `F`. -/
@[expose] def periodFixedField : IntermediateField F B where
  carrier := {b : B | ∀ g : G, g • b = b}
  add_mem' {x y} hx hy g := by rw [smul_add, hx g, hy g]
  zero_mem' g := smul_zero g
  mul_mem' {x y} hx hy g := by rw [smul_mul', hx g, hy g]
  one_mem' g := smul_one g
  inv_mem' {x} hx g := by
    by_cases hx0 : x = 0
    · subst hx0; simp
    · apply mul_right_cancel₀ hx0
      calc (g • x⁻¹) * x = (g • x⁻¹) * (g • x) := by rw [hx g]
        _ = g • (x⁻¹ * x) := (smul_mul' g x⁻¹ x).symm
        _ = 1 := by rw [inv_mul_cancel₀ hx0, smul_one]
        _ = x⁻¹ * x := (inv_mul_cancel₀ hx0).symm
  algebraMap_mem' r g := by rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]

/-- Membership characterization for `periodFixedField G F B`. -/
@[simp, grind =]
theorem mem_periodFixedField_iff {b : B} :
    b ∈ periodFixedField G F B ↔ ∀ g : G, g • b = b := Iff.rfl

variable {G F}
variable {V : Type*} [AddCommGroup V] [Module F V]

/-- Semilinear action of `g : G` on `B` viewed as an `F`-linear endomorphism `B →ₗ[F] B`. -/
@[expose] def periodElemLin (g : G) : B →ₗ[F] B where
  toFun b := g • b
  map_add' x y := smul_add g x y
  map_smul' r x := by simp [smul_comm]

/-- Diagonal `G`-action `g • (b ⊗ v) = (g • b) ⊗ ρ(g)(v)` on `B ⊗[F] V`. -/
@[expose] noncomputable def periodDiagLin (ρ : Representation F G V) (g : G) :
    (B ⊗[F] V) →ₗ[F] (B ⊗[F] V) :=
  TensorProduct.map (periodElemLin B g) (ρ g)

/-- Action of `periodDiagLin` on a pure tensor. -/
@[simp, grind =]
theorem periodDiagLin_tmul (ρ : Representation F G V) (g : G) (b : B) (v : V) :
    periodDiagLin B ρ g (b ⊗ₜ[F] v) = (g • b) ⊗ₜ[F] (ρ g v) := rfl

/-- Semilinearity of `periodDiagLin` with respect to `B`-scalars. -/
theorem periodDiagLin_smul (ρ : Representation F G V) (g : G) (b : B) (z : B ⊗[F] V) :
    periodDiagLin B ρ g (b • z) = (g • b) • periodDiagLin B ρ g z := by
  induction z using TensorProduct.inductionOn with
  | tmul c v =>
    change periodDiagLin B ρ g ((b * c) ⊗ₜ[F] v) = (g • b) • ((g • c) ⊗ₜ[F] ρ g v)
    rw [periodDiagLin_tmul, smul_mul']
    rfl
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

/-- Fontaine's Dieudonné `B^G`-vector space `D_B(ρ) = (B ⊗_F V)^G`. -/
@[expose] noncomputable def fontaineDieudonne (ρ : Representation F G V) :
    Submodule (periodFixedField G F B) (B ⊗[F] V) where
  carrier := {z : B ⊗[F] V | ∀ g : G, periodDiagLin B ρ g z = z}
  zero_mem' _ := map_zero _
  add_mem' {x y} hx hy g := by rw [map_add, hx g, hy g]
  smul_mem' c {x} hx g := by
    change periodDiagLin B ρ g ((c : B) • x) = (c : B) • x
    rw [periodDiagLin_smul, c.2 g, hx g]

/-- Membership characterization for `fontaineDieudonne`. -/
@[simp, grind =]
theorem mem_fontaineDieudonne_iff {ρ : Representation F G V} {z : B ⊗[F] V} :
    z ∈ fontaineDieudonne B ρ ↔ ∀ g : G, periodDiagLin B ρ g z = z := Iff.rfl

/-- Fontaine's `B`-linear comparison homomorphism `B ⊗_{B^G} D_B(ρ) →ₗ[B] B ⊗_F V`. -/
@[expose] noncomputable def fontaineComparisonMap (ρ : Representation F G V) :
    B ⊗[periodFixedField G F B] fontaineDieudonne B ρ →ₗ[B] B ⊗[F] V :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun b :=
        { toFun d := b • d.1
          map_add' d₁ d₂ := smul_add b d₁.1 d₂.1
          map_smul' c d := by
            change b • ((c : B) • d.1) = (c : B) • (b • d.1)
            rw [smul_smul, mul_comm, ← smul_smul] }
      map_add' b₁ b₂ := LinearMap.ext fun d ↦ add_smul b₁ b₂ d.1
      map_smul' b₁ b₂ := LinearMap.ext fun d ↦ mul_smul b₁ b₂ d.1 }

/-- Evaluation of `fontaineComparisonMap` on a pure tensor. -/
@[simp, grind =]
theorem fontaineComparisonMap_tmul (ρ : Representation F G V) (b : B)
    (d : fontaineDieudonne B ρ) :
    fontaineComparisonMap B ρ (b ⊗ₜ[periodFixedField G F B] d) = b • d.1 := rfl

private lemma linearIndependent_coe_of_fontaineDieudonne (ρ : Representation F G V) :
    ∀ (r : ℕ) (w : Fin r → fontaineDieudonne B ρ),
      LinearIndependent (periodFixedField G F B) w →
      LinearIndependent B (fun i : Fin r ↦ (w i : B ⊗[F] V))
  | 0, _, _ => linearIndependent_empty_type
  | m + 1, w, hw => by
    rw [Fintype.linearIndependent_iff]
    intro coeff hsum
    have hw_tail : LinearIndependent (periodFixedField G F B) (fun j : Fin m ↦ w j.succ) :=
      hw.comp Fin.succ (Fin.succ_injective m)
    have ih := linearIndependent_coe_of_fontaineDieudonne ρ m (fun j ↦ w j.succ) hw_tail
    by_cases hc0 : coeff 0 = 0
    · have htail_sum : ∑ j : Fin m, coeff j.succ • (w j.succ : B ⊗[F] V) = 0 := by
        simpa [Fin.sum_univ_succ, hc0] using hsum
      have htail0 := Fintype.linearIndependent_iff.mp ih (fun j ↦ coeff j.succ) htail_sum
      intro i
      exact Fin.cases hc0 htail0 i
    · exfalso
      have hnorm : (w 0 : B ⊗[F] V) +
          ∑ j : Fin m, ((coeff 0)⁻¹ * coeff j.succ) • (w j.succ : B ⊗[F] V) = 0 := by
        have hmul := congrArg (fun z : B ⊗[F] V ↦ (coeff 0)⁻¹ • z) hsum
        rw [Fin.sum_univ_succ, smul_add, smul_smul, inv_mul_cancel₀ hc0, one_smul,
          Finset.smul_sum, smul_zero] at hmul
        simpa [smul_smul] using hmul
      have hfixed : ∀ (j : Fin m) (g : G),
          g • ((coeff 0)⁻¹ * coeff j.succ) = (coeff 0)⁻¹ * coeff j.succ := by
        intro j₀ g
        have hg := congrArg (periodDiagLin B ρ g) hnorm
        rw [map_add, (w 0).2 g, map_sum, map_zero] at hg
        have hg' : (w 0 : B ⊗[F] V) +
            ∑ j : Fin m, (g • ((coeff 0)⁻¹ * coeff j.succ)) • (w j.succ : B ⊗[F] V) = 0 := by
          convert hg using 2
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [periodDiagLin_smul, (w j.succ).2 g]
        have hdiff : ∑ j : Fin m,
            (g • ((coeff 0)⁻¹ * coeff j.succ) - (coeff 0)⁻¹ * coeff j.succ) •
              (w j.succ : B ⊗[F] V) = 0 := by
          have hsub := sub_eq_zero.mpr (hg'.trans hnorm.symm)
          rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib] at hsub
          refine Eq.trans ?_ hsub
          exact Finset.sum_congr rfl fun j _ ↦ sub_smul _ _ _
        have hzero := Fintype.linearIndependent_iff.mp ih
          (fun j ↦ g • ((coeff 0)⁻¹ * coeff j.succ) - (coeff 0)⁻¹ * coeff j.succ) hdiff j₀
        exact sub_eq_zero.mp hzero
      let μ : Fin (m + 1) → periodFixedField G F B :=
        Fin.cons 1 (fun j : Fin m ↦ ⟨(coeff 0)⁻¹ * coeff j.succ, hfixed j⟩)
      have hμsum : ∑ i : Fin (m + 1), μ i • w i = 0 := by
        apply Subtype.ext
        rw [Fin.sum_univ_succ]
        change ((μ 0 • w 0 : fontaineDieudonne B ρ) : B ⊗[F] V) +
          (fontaineDieudonne B ρ).subtype (∑ x : Fin m, μ x.succ • w x.succ) = 0
        rw [map_sum]
        dsimp [μ]
        change (1 : B) • (w 0 : B ⊗[F] V) +
          ∑ x : Fin m, ((coeff 0)⁻¹ * coeff x.succ) • (w x.succ : B ⊗[F] V) = 0
        rwa [one_smul]
      exact one_ne_zero (Fintype.linearIndependent_iff.mp hw μ hμsum 0)

/-- **Artin–Fontaine Comparison Injectivity**: `fontaineComparisonMap B ρ` is injective. -/
theorem injective_fontaineComparisonMap (ρ : Representation F G V) :
    Function.Injective (fontaineComparisonMap B ρ) := by
  classical
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro t ht
  rw [Submodule.mem_bot]
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset t
  rw [hs] at ht ⊢
  let E := periodFixedField G F B
  let W : Submodule E (fontaineDieudonne B ρ) :=
    Submodule.span E (s.image fun p : B × fontaineDieudonne B ρ ↦ p.2)
  have _ : FiniteDimensional E W := Module.Finite.span_of_finite E (Finset.finite_toSet _)
  let n := Module.finrank E W
  let bW : Module.Basis (Fin n) E W := Module.finBasis E W
  have hlinW : LinearIndependent E (fun i : Fin n ↦ (bW i : fontaineDieudonne B ρ)) :=
    bW.linearIndependent.map' W.subtype W.ker_subtype
  have hlinB : LinearIndependent B (fun i : Fin n ↦ ((bW i : fontaineDieudonne B ρ) : B ⊗[F] V)) :=
    linearIndependent_coe_of_fontaineDieudonne B ρ n _ hlinW
  have hmem : ∀ p ∈ s, p.2 ∈ W := fun p hp ↦ Submodule.subset_span (Finset.mem_image_of_mem _ hp)
  have hexp : ∀ (p : B × fontaineDieudonne B ρ) (hp : p ∈ s),
      p.1 ⊗ₜ[E] p.2 = ∑ i : Fin n,
        (p.1 * ((bW.repr ⟨p.2, hmem p hp⟩ i : E) : B)) ⊗ₜ[E] (bW i : fontaineDieudonne B ρ) := by
    intro p hp
    have hd : p.2 = ∑ i : Fin n, (bW.repr ⟨p.2, hmem p hp⟩ i) • (bW i : fontaineDieudonne B ρ) := by
      have h := congrArg W.subtype (bW.sum_repr ⟨p.2, hmem p hp⟩).symm
      rw [map_sum] at h
      exact h
    conv_lhs => rw [hd]
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm]; rfl
  have hsum_eq : (∑ p ∈ s, p.1 ⊗ₜ[E] p.2) =
      ∑ i : Fin n,
        (∑ p ∈ s.attach, p.1.1 * ((bW.repr ⟨p.1.2, hmem p.1 p.2⟩ i : E) : B)) ⊗ₜ[E]
          (bW i : fontaineDieudonne B ρ) := by
    rw [← Finset.sum_attach s (fun p ↦ p.1 ⊗ₜ[E] p.2)]
    have h1 : ∀ q : {p // p ∈ s}, q.1.1 ⊗ₜ[E] q.1.2 =
        ∑ i : Fin n, (q.1.1 * ((bW.repr ⟨q.1.2, hmem q.1 q.2⟩ i : E) : B)) ⊗ₜ[E]
          (bW i : fontaineDieudonne B ρ) := fun q ↦ hexp q.1 q.2
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TensorProduct.sum_tmul]
  rw [hsum_eq] at ht ⊢
  rw [LinearMap.mem_ker] at ht
  have ht' : ∑ i : Fin n,
      (∑ p ∈ s.attach, p.1.1 * ((bW.repr ⟨p.1.2, hmem p.1 p.2⟩ i : E) : B)) •
        ((bW i : fontaineDieudonne B ρ) : B ⊗[F] V) = 0 := by
    rw [← ht, map_sum]; rfl
  have hcoeff0 := Fintype.linearIndependent_iff.mp hlinB
    (fun i ↦ ∑ p ∈ s.attach, p.1.1 * ((bW.repr ⟨p.1.2, hmem p.1 p.2⟩ i : E) : B)) ht'
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [hcoeff0 i, TensorProduct.zero_tmul]

private lemma exists_linearIndependent_of_not_finiteDimensional {K M : Type*} [Field K]
    [AddCommGroup M] [Module K M] (hinf : ¬ FiniteDimensional K M) :
    ∀ k : ℕ, ∃ w : Fin k → M, LinearIndependent K w
  | 0 => ⟨Fin.elim0, linearIndependent_empty_type⟩
  | k + 1 => by
    obtain ⟨w, hw⟩ := exists_linearIndependent_of_not_finiteDimensional hinf k
    let S : Submodule K M := Submodule.span K (Set.range w)
    have hSfin : FiniteDimensional K S := Module.Finite.span_of_finite K (Set.finite_range w)
    have hSne : S ≠ ⊤ := fun htop ↦ hinf <| by
      have : Module.Finite K (⊤ : Submodule K M) := htop ▸ hSfin
      exact Module.Finite.of_surjective (Submodule.topEquiv.toLinearMap)
        Submodule.topEquiv.surjective
    obtain ⟨x, hx⟩ : ∃ x : M, x ∉ S := by
      by_contra hall; push Not at hall
      exact hSne (eq_top_iff.mpr fun z _ ↦ hall z)
    exact ⟨Fin.cons x w, linearIndependent_finCons.mpr ⟨hw, hx⟩⟩

/-- For a finite-dimensional `F`-representation `V`, `fontaineDieudonne B ρ` is
finite-dimensional over `periodFixedField G F B`. -/
theorem finiteDimensional_fontaineDieudonne [FiniteDimensional F V] (ρ : Representation F G V) :
    FiniteDimensional (periodFixedField G F B) (fontaineDieudonne B ρ) := by
  by_contra hinf
  obtain ⟨w, hw⟩ := exists_linearIndependent_of_not_finiteDimensional hinf (Module.finrank F V + 1)
  have hwB := linearIndependent_coe_of_fontaineDieudonne B ρ (Module.finrank F V + 1) w hw
  let bBV : Module.Basis (Fin (Module.finrank F V)) B (B ⊗[F] V) :=
    (Module.finBasis F V).baseChange B
  have _ : FiniteDimensional B (B ⊗[F] V) := Module.Finite.of_basis bBV
  have hle := hwB.fintype_card_le_finrank
  rw [Fintype.card_fin, Module.finrank_eq_card_basis bBV, Fintype.card_fin] at hle
  omega

/-- **Fontaine's Dimension Inequality**: `dim_{B^G} D_B(ρ) ≤ dim_F V`. -/
theorem finrank_fontaineDieudonne_le [FiniteDimensional F V] (ρ : Representation F G V) :
    Module.finrank (periodFixedField G F B) (fontaineDieudonne B ρ) ≤ Module.finrank F V := by
  have _ := finiteDimensional_fontaineDieudonne B ρ
  let r := Module.finrank (periodFixedField G F B) (fontaineDieudonne B ρ)
  let bD : Module.Basis (Fin r) (periodFixedField G F B) (fontaineDieudonne B ρ) :=
    Module.finBasis (periodFixedField G F B) (fontaineDieudonne B ρ)
  have hwB := linearIndependent_coe_of_fontaineDieudonne B ρ r bD bD.linearIndependent
  let bBV : Module.Basis (Fin (Module.finrank F V)) B (B ⊗[F] V) :=
    (Module.finBasis F V).baseChange B
  have _ : FiniteDimensional B (B ⊗[F] V) := Module.Finite.of_basis bBV
  simpa [r, Module.finrank_eq_card_basis bBV] using hwB.fintype_card_le_finrank

/-- Fontaine's `B`-admissibility predicate: `FiniteDimensional F V` and
`dim_{B^G} D_B(ρ) = dim_F V`. -/
def IsPeriodAdmissible (ρ : Representation F G V) : Prop :=
  FiniteDimensional F V ∧
    Module.finrank (periodFixedField G F B) (fontaineDieudonne B ρ) = Module.finrank F V

/-- Characterization of `IsPeriodAdmissible`. -/
@[simp, grind =]
theorem isPeriodAdmissible_iff {ρ : Representation F G V} :
    IsPeriodAdmissible B ρ ↔
      FiniteDimensional F V ∧
        Module.finrank (periodFixedField G F B) (fontaineDieudonne B ρ) = Module.finrank F V :=
  Iff.rfl

/-- Every finite-dimensional trivial representation is `B`-admissible. -/
theorem isPeriodAdmissible_trivial [FiniteDimensional F V] :
    IsPeriodAdmissible B (1 : Representation F G V) := by
  have _ := finiteDimensional_fontaineDieudonne B (1 : Representation F G V)
  let E := periodFixedField G F B
  let bD := (Module.finBasis E (fontaineDieudonne B (1 : Representation F G V))).baseChange B
  let bV := (Module.finBasis F V).baseChange B
  have _ : FiniteDimensional B (B ⊗[E] fontaineDieudonne B (1 : Representation F G V)) :=
    Module.Finite.of_basis bD
  have _ : FiniteDimensional B (B ⊗[F] V) := Module.Finite.of_basis bV
  have hsurj : Function.Surjective (fontaineComparisonMap B (1 : Representation F G V)) := by
    intro w
    change w ∈ LinearMap.range (fontaineComparisonMap B (1 : Representation F G V))
    induction w using TensorProduct.inductionOn with
    | tmul b v =>
      have hv : (1 : B) ⊗ₜ[F] v ∈ fontaineDieudonne B (1 : Representation F G V) := fun g ↦ by
        change (g • (1 : B)) ⊗ₜ[F] v = 1 ⊗ₜ[F] v; rw [smul_one]
      refine ⟨b ⊗ₜ ⟨1 ⊗ₜ[F] v, hv⟩, ?_⟩
      rw [fontaineComparisonMap_tmul]
      change b • ((1 : B) ⊗ₜ[F] v) = b ⊗ₜ[F] v
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    | add x y hx hy => exact add_mem hx hy
  have hinj := injective_fontaineComparisonMap B (1 : Representation F G V)
  have hfin := congrArg (fun S : Submodule B (B ⊗[F] V) ↦ Module.finrank B S)
    (LinearMap.range_eq_top.mpr hsurj)
  rw [LinearMap.finrank_range_of_inj hinj, finrank_top, Module.finrank_eq_card_basis bD,
    Module.finrank_eq_card_basis bV, Fintype.card_fin, Fintype.card_fin] at hfin
  exact ⟨inferInstance, hfin⟩

/-- Sharpness witness: on `F = B = ℚ` with `G = ConjAct ℚˣ` acting trivially by conjugation, the
tautological unit-scaling character is not `ℚ`-admissible. -/
theorem exists_not_isPeriodAdmissible :
    ∃ (inst : SMulCommClass (ConjAct ℚˣ) ℚ ℚ) (ρ : Representation ℚ (ConjAct ℚˣ) ℚ),
      ¬ @IsPeriodAdmissible (ConjAct ℚˣ) ℚ ℚ _ _ _ _ _ inst ℚ _ _ ρ := by
  let inst : SMulCommClass (ConjAct ℚˣ) ℚ ℚ :=
    ⟨fun g a b ↦ by
      change ((ConjAct.ofConjAct g : ℚˣ) : ℚ) * (a * b) *
          ((ConjAct.ofConjAct g⁻¹ : ℚˣ) : ℚ) =
        a * (((ConjAct.ofConjAct g : ℚˣ) : ℚ) * b * ((ConjAct.ofConjAct g⁻¹ : ℚˣ) : ℚ))
      ring⟩
  let ρ : Representation ℚ (ConjAct ℚˣ) ℚ :=
    { toFun g := ((ConjAct.ofConjAct g : ℚˣ) : ℚ) • LinearMap.id
      map_one' := by ext; simp
      map_mul' u v := LinearMap.ext fun x ↦ by simp; ring }
  refine ⟨inst, ρ, fun h ↦ ?_⟩
  have hbot : @fontaineDieudonne (ConjAct ℚˣ) ℚ ℚ _ _ _ _ _ inst ℚ _ _ ρ = ⊥ := by
    rw [eq_bot_iff]; intro z hz; rw [Submodule.mem_bot]
    obtain ⟨q, rfl⟩ : ∃ q : ℚ, q ⊗ₜ[ℚ] (1 : ℚ) = z := by
      refine ⟨TensorProduct.rid ℚ ℚ z, ?_⟩
      have hq := (TensorProduct.rid ℚ ℚ).symm_apply_apply z
      rwa [TensorProduct.rid_symm_apply] at hq
    let g0 : ConjAct ℚˣ := ConjAct.toConjAct (-1 : ℚˣ)
    have hm := hz g0
    have hg0q : g0 • q = q := by
      change ((ConjAct.ofConjAct g0 : ℚˣ) : ℚ) * q * ((ConjAct.ofConjAct g0⁻¹ : ℚˣ) : ℚ) = q
      simp [g0]
    have hneg : periodDiagLin ℚ ρ g0 (q ⊗ₜ[ℚ] (1 : ℚ)) = -(q ⊗ₜ[ℚ] (1 : ℚ)) := by
      rw [periodDiagLin_tmul, hg0q]
      change q ⊗ₜ[ℚ] ((((-1 : ℚˣ) : ℚ) • (1 : ℚ))) = -(q ⊗ₜ[ℚ] (1 : ℚ))
      simp [TensorProduct.tmul_neg]
    rw [hneg] at hm
    have h2 : (2 : ℚ) • (q ⊗ₜ[ℚ] (1 : ℚ)) = 0 := by
      rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hm.symm
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hdim := h.2
  rw [hbot, finrank_bot, Module.finrank_self] at hdim
  exact zero_ne_one hdim

end FontaineDieudonne

/-! ### Section 2: Exact-Category Closure of `B`-Admissible Representations -/

section PeriodAdmissibleCategory

section PeriodExactProofs
variable {F G B : Type*} [Field F] [Group G] [Field B] [Algebra F B]
  [MulSemiringAction G B] [SMulCommClass G F B]

private lemma periodDiagLin_tensorMap_comm {V W : Type*} [AddCommGroup V] [Module F V]
    [DistribMulAction G V] [SMulCommClass G F V] [AddCommGroup W] [Module F W]
    [DistribMulAction G W] [SMulCommClass G F W]
    (f : V →ₗ[F] W) (hf : ∀ (g : G) (v : V), f (g • v) = g • f v) (g : G) (z : B ⊗[F] V) :
    periodDiagLin B (Representation.ofDistribMulAction F G W) g
        (TensorProduct.map LinearMap.id f z) =
      TensorProduct.map LinearMap.id f
        (periodDiagLin B (Representation.ofDistribMulAction F G V) g z) := by
  induction z using TensorProduct.inductionOn with
  | tmul b v => simp [hf]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

private noncomputable def fontaineDieudonneMap {V W : Type*} [AddCommGroup V] [Module F V]
    [DistribMulAction G V] [SMulCommClass G F V] [AddCommGroup W] [Module F W]
    [DistribMulAction G W] [SMulCommClass G F W]
    (f : V →ₗ[F] W) (hf : ∀ (g : G) (v : V), f (g • v) = g • f v) :
    fontaineDieudonne B (Representation.ofDistribMulAction F G V) →ₗ[periodFixedField G F B]
      fontaineDieudonne B (Representation.ofDistribMulAction F G W) where
  toFun d := ⟨TensorProduct.map LinearMap.id f d.1, fun g ↦ by
    rw [periodDiagLin_tensorMap_comm f hf g d.1, d.2 g]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' c d := Subtype.ext <| by
    change TensorProduct.map LinearMap.id f ((c : B) • d.1) =
      (c : B) • TensorProduct.map LinearMap.id f d.1
    induction d.1 using TensorProduct.inductionOn with
    | tmul b v => rfl
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

private lemma tensorMap_injective_of_field {V W : Type*} [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] (f : V →ₗ[F] W) (hf : Function.Injective f) :
    Function.Injective (TensorProduct.map (LinearMap.id : B →ₗ[F] B) f) := by
  obtain ⟨s, hs⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine Function.LeftInverse.injective (g := TensorProduct.map (LinearMap.id : B →ₗ[F] B) s)
    fun z ↦ ?_
  change (TensorProduct.map LinearMap.id s ∘ₗ TensorProduct.map LinearMap.id f) z = z
  rw [← TensorProduct.map_comp, LinearMap.id_comp, hs, TensorProduct.map_id, LinearMap.id_apply]

private lemma exact_fontaineDieudonne_sub_quot {V : Type*} [AddCommGroup V] [Module F V]
    [DistribMulAction G V] [SMulCommClass G F V] (S : OrdinaryFiltration F G V) :
    Function.Exact
      (fontaineDieudonneMap (B := B) (SubRep.subtype S) (SubRep.subtype_smul S))
      (fontaineDieudonneMap (B := B) S.toQuotient S.toQuotient_smul) := by
  have hex_tensor : Function.Exact
      (TensorProduct.map (LinearMap.id : B →ₗ[F] B) (SubRep.subtype S))
      (TensorProduct.map (LinearMap.id : B →ₗ[F] B) S.toQuotient) := by
    obtain ⟨s, hs⟩ := S.toQuotient.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr S.toQuotient_surjective)
    let rFun : V →ₗ[F] SubRep S :=
      { toFun := fun v ↦ ⟨⟨v - s (S.toQuotient v), by
          rw [← S.toQuotient_eq_zero_iff, map_sub]
          have h1 : S.toQuotient (s (S.toQuotient v)) = S.toQuotient v :=
            congrArg (fun f : OrdinaryQuotient S →ₗ[F] OrdinaryQuotient S ↦ f (S.toQuotient v)) hs
          rw [h1, sub_self]⟩⟩
        map_add' := fun u v ↦ SubRep.ext <| Subtype.ext <| by
          change (u + v) - s (S.toQuotient (u + v)) =
            (u - s (S.toQuotient u)) + (v - s (S.toQuotient v))
          rw [map_add, map_add]; abel
        map_smul' := fun a v ↦ SubRep.ext <| Subtype.ext <| by
          change a • v - s (S.toQuotient (a • v)) = a • (v - s (S.toQuotient v))
          rw [map_smul, map_smul, smul_sub] }
    have hsplit : (SubRep.subtype S).comp rFun + s.comp S.toQuotient = LinearMap.id := by
      ext v; simp [rFun]
    rw [LinearMap.exact_iff]; ext z
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hz
      refine ⟨TensorProduct.map (LinearMap.id : B →ₗ[F] B) rFun z, ?_⟩
      have hcomp :
          TensorProduct.map (LinearMap.id : B →ₗ[F] B) (SubRep.subtype S)
            (TensorProduct.map (LinearMap.id : B →ₗ[F] B) rFun z) +
          TensorProduct.map (LinearMap.id : B →ₗ[F] B) s
            (TensorProduct.map (LinearMap.id : B →ₗ[F] B) S.toQuotient z) = z := by
        have h1 : TensorProduct.map (LinearMap.id : B →ₗ[F] B) (SubRep.subtype S)
            (TensorProduct.map (LinearMap.id : B →ₗ[F] B) rFun z) =
            TensorProduct.map (LinearMap.id : B →ₗ[F] B) ((SubRep.subtype S).comp rFun) z := by
          change (TensorProduct.map LinearMap.id (SubRep.subtype S) ∘ₗ
            TensorProduct.map LinearMap.id rFun) z = _
          rw [← TensorProduct.map_comp, LinearMap.id_comp]
        have h2 : TensorProduct.map (LinearMap.id : B →ₗ[F] B) s
            (TensorProduct.map (LinearMap.id : B →ₗ[F] B) S.toQuotient z) =
            TensorProduct.map (LinearMap.id : B →ₗ[F] B) (s.comp S.toQuotient) z := by
          change (TensorProduct.map LinearMap.id s ∘ₗ
            TensorProduct.map LinearMap.id S.toQuotient) z = _
          rw [← TensorProduct.map_comp, LinearMap.id_comp]
        rw [h1, h2, ← LinearMap.add_apply, ← TensorProduct.map_add_right, hsplit,
          TensorProduct.map_id, LinearMap.id_apply]
      rw [hz, map_zero, add_zero] at hcomp
      exact hcomp
    · rintro ⟨u, rfl⟩
      have hzero : TensorProduct.map (LinearMap.id : B →ₗ[F] B)
          (S.toQuotient ∘ₗ SubRep.subtype S) = 0 := by
        ext b x; simp [S.toQuotient_eq_zero_iff.mpr x.val.2]
      change (TensorProduct.map (LinearMap.id : B →ₗ[F] B) S.toQuotient ∘ₗ
        TensorProduct.map (LinearMap.id : B →ₗ[F] B) (SubRep.subtype S)) u = 0
      rw [← TensorProduct.map_comp, LinearMap.id_comp, hzero, LinearMap.zero_apply]
  rw [LinearMap.exact_iff]; ext d
  simp only [LinearMap.mem_ker, LinearMap.mem_range, Subtype.ext_iff]
  change TensorProduct.map LinearMap.id S.toQuotient d.1 = 0 ↔
    ∃ x : fontaineDieudonne B (Representation.ofDistribMulAction F G (SubRep S)),
      TensorProduct.map LinearMap.id (SubRep.subtype S) x.1 = d.1
  constructor
  · intro h0
    obtain ⟨u, hu⟩ := (LinearMap.exact_iff.mp hex_tensor ▸ h0 :
      d.1 ∈ LinearMap.range (TensorProduct.map (LinearMap.id : B →ₗ[F] B) (SubRep.subtype S)))
    refine ⟨⟨u, fun g ↦ tensorMap_injective_of_field (B := B) (SubRep.subtype S)
      (SubRep.subtype_injective S) ?_⟩, hu⟩
    rw [← periodDiagLin_tensorMap_comm (SubRep.subtype S) (SubRep.subtype_smul S) g u, hu, d.2 g]
  · rintro ⟨x, hx⟩
    rw [← hx]
    have hmem : TensorProduct.map (LinearMap.id : B →ₗ[F] B) (SubRep.subtype S) x.1 ∈
        LinearMap.ker (TensorProduct.map (LinearMap.id : B →ₗ[F] B) S.toQuotient) := by
      rw [LinearMap.exact_iff.mp hex_tensor]; exact ⟨x.1, rfl⟩
    exact hmem

private lemma isPeriodAdmissible_of_equiv {V W : Type*} [AddCommGroup V] [Module F V]
    [DistribMulAction G V] [SMulCommClass G F V] [AddCommGroup W] [Module F W]
    [DistribMulAction G W] [SMulCommClass G F W] (e : V ≃ₗ[F] W)
    (he : ∀ (g : G) (v : V), e (g • v) = g • e v)
    (hV : IsPeriodAdmissible B (Representation.ofDistribMulAction F G V)) :
    IsPeriodAdmissible B (Representation.ofDistribMulAction F G W) := by
  have _ : FiniteDimensional F V := hV.1
  have _ : FiniteDimensional F W := Module.Finite.equiv e
  have he_symm : ∀ (g : G) (w : W), e.symm (g • w) = g • e.symm w := fun g w ↦
    e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])
  let eD : fontaineDieudonne B (Representation.ofDistribMulAction F G V) ≃ₗ[periodFixedField G F B]
      fontaineDieudonne B (Representation.ofDistribMulAction F G W) :=
    LinearEquiv.ofLinearMap (fontaineDieudonneMap (B := B) e.toLinearMap he)
      (fontaineDieudonneMap (B := B) e.symm.toLinearMap he_symm)
      (LinearMap.ext fun d ↦ Subtype.ext <| by
        change (TensorProduct.map LinearMap.id e.toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id e.symm.toLinearMap) d.1 = d.1
        rw [← TensorProduct.map_comp, LinearMap.id_comp,
          show e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id by ext; simp,
          TensorProduct.map_id, LinearMap.id_apply])
      (LinearMap.ext fun d ↦ Subtype.ext <| by
        change (TensorProduct.map LinearMap.id e.symm.toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id e.toLinearMap) d.1 = d.1
        rw [← TensorProduct.map_comp, LinearMap.id_comp,
          show e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id by ext; simp,
          TensorProduct.map_id, LinearMap.id_apply])
  rw [isPeriodAdmissible_iff] at hV ⊢
  exact ⟨inferInstance, by rw [← eD.finrank_eq, hV.2, e.finrank_eq]⟩

private lemma isPeriodAdmissible_sub_and_quot {V : Type*} [AddCommGroup V] [Module F V]
    [DistribMulAction G V] [SMulCommClass G F V] (S : OrdinaryFiltration F G V)
    (hV : IsPeriodAdmissible B (Representation.ofDistribMulAction F G V)) :
    IsPeriodAdmissible B (Representation.ofDistribMulAction F G (SubRep S)) ∧
      IsPeriodAdmissible B (Representation.ofDistribMulAction F G (OrdinaryQuotient S)) := by
  have _ : FiniteDimensional F V := hV.1
  let eSub : SubRep S ≃ₗ[F] S.filPlus :=
    { toFun := SubRep.val, invFun := SubRep.of, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let eQuot : OrdinaryQuotient S ≃ₗ[F] (V ⧸ S.filPlus) :=
    { toFun := OrdinaryQuotient.val, invFun := OrdinaryQuotient.of,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have _ : FiniteDimensional F (SubRep S) := Module.Finite.equiv eSub.symm
  have _ : FiniteDimensional F (OrdinaryQuotient S) := Module.Finite.equiv eQuot.symm
  have _ := finiteDimensional_fontaineDieudonne B (Representation.ofDistribMulAction F G V)
  have _ := finiteDimensional_fontaineDieudonne B (Representation.ofDistribMulAction F G (SubRep S))
  have _ := finiteDimensional_fontaineDieudonne B
    (Representation.ofDistribMulAction F G (OrdinaryQuotient S))
  let fSub := fontaineDieudonneMap (B := B) (SubRep.subtype S) (SubRep.subtype_smul S)
  let fQuot := fontaineDieudonneMap (B := B) S.toQuotient S.toQuotient_smul
  have hinj : Function.Injective fSub := fun d₁ d₂ h ↦
    Subtype.ext (tensorMap_injective_of_field (B := B) (SubRep.subtype S)
      (SubRep.subtype_injective S) (congrArg Subtype.val h))
  have hex : LinearMap.range fSub = LinearMap.ker fQuot :=
    (LinearMap.exact_iff.mp (exact_fontaineDieudonne_sub_quot (B := B) S)).symm
  have hker_dim : Module.finrank (periodFixedField G F B) (LinearMap.ker fQuot) =
      Module.finrank (periodFixedField G F B)
        (fontaineDieudonne B (Representation.ofDistribMulAction F G (SubRep S))) := by
    rw [← hex, LinearMap.finrank_range_of_inj hinj]
  have hrng_le := Submodule.finrank_le (LinearMap.range fQuot)
  have hrn := LinearMap.finrank_range_add_finrank_ker fQuot
  have hsub_le := finrank_fontaineDieudonne_le B (Representation.ofDistribMulAction F G (SubRep S))
  have hquot_le := finrank_fontaineDieudonne_le B
    (Representation.ofDistribMulAction F G (OrdinaryQuotient S))
  have hV_sum : Module.finrank F (OrdinaryQuotient S) + Module.finrank F (SubRep S) =
      Module.finrank F V := by
    rw [eQuot.finrank_eq, eSub.finrank_eq]; exact Submodule.finrank_quotient_add_finrank S.filPlus
  have hV_eq := hV.2
  refine ⟨⟨inferInstance, ?_⟩, ⟨inferInstance, ?_⟩⟩ <;> omega

private lemma isPeriodAdmissible_prod {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁]
    [DistribMulAction G V₁] [SMulCommClass G F V₁] [AddCommGroup V₂] [Module F V₂]
    [DistribMulAction G V₂] [SMulCommClass G F V₂]
    (h₁ : IsPeriodAdmissible B (Representation.ofDistribMulAction F G V₁))
    (h₂ : IsPeriodAdmissible B (Representation.ofDistribMulAction F G V₂)) :
    IsPeriodAdmissible B (Representation.ofDistribMulAction F G (V₁ × V₂)) := by
  have _ : FiniteDimensional F V₁ := h₁.1
  have _ : FiniteDimensional F V₂ := h₂.1
  have _ := finiteDimensional_fontaineDieudonne B (Representation.ofDistribMulAction F G V₁)
  have _ := finiteDimensional_fontaineDieudonne B (Representation.ofDistribMulAction F G V₂)
  have _ := finiteDimensional_fontaineDieudonne B (Representation.ofDistribMulAction F G (V₁ × V₂))
  let inlM := fontaineDieudonneMap (B := B) (LinearMap.inl F V₁ V₂)
    (fun (g : G) (v : V₁) ↦ by change (g • v, (0 : V₂)) = (g • v, g • (0 : V₂)); rw [smul_zero])
  let inrM := fontaineDieudonneMap (B := B) (LinearMap.inr F V₁ V₂)
    (fun (g : G) (v : V₂) ↦ by change ((0 : V₁), g • v) = (g • (0 : V₁), g • v); rw [smul_zero])
  let fstM := fontaineDieudonneMap (B := B) (LinearMap.fst F V₁ V₂)
    (fun (_ : G) (_ : V₁ × V₂) ↦ rfl)
  let sndM := fontaineDieudonneMap (B := B) (LinearMap.snd F V₁ V₂)
    (fun (_ : G) (_ : V₁ × V₂) ↦ rfl)
  let e : (fontaineDieudonne B (Representation.ofDistribMulAction F G V₁) ×
      fontaineDieudonne B (Representation.ofDistribMulAction F G V₂)) ≃ₗ[periodFixedField G F B]
      fontaineDieudonne B (Representation.ofDistribMulAction F G (V₁ × V₂)) :=
    LinearEquiv.ofLinearMap (inlM.coprod inrM) (fstM.prod sndM)
      (LinearMap.ext fun d ↦ Subtype.ext <| by
        change TensorProduct.map LinearMap.id (LinearMap.inl F V₁ V₂)
            (TensorProduct.map LinearMap.id (LinearMap.fst F V₁ V₂) d.1) +
          TensorProduct.map LinearMap.id (LinearMap.inr F V₁ V₂)
            (TensorProduct.map LinearMap.id (LinearMap.snd F V₁ V₂) d.1) = d.1
        induction d.1 using TensorProduct.inductionOn with
        | tmul b v =>
          simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.fst_apply,
            LinearMap.snd_apply, LinearMap.inl_apply, LinearMap.inr_apply, ← TensorProduct.tmul_add]
          congr 1; ext <;> simp
        | add x y hx hy =>
          rw [map_add, map_add, map_add, map_add]
          calc _ = (TensorProduct.map LinearMap.id (LinearMap.inl F V₁ V₂)
                  (TensorProduct.map LinearMap.id (LinearMap.fst F V₁ V₂) x) +
                TensorProduct.map LinearMap.id (LinearMap.inr F V₁ V₂)
                  (TensorProduct.map LinearMap.id (LinearMap.snd F V₁ V₂) x)) +
              (TensorProduct.map LinearMap.id (LinearMap.inl F V₁ V₂)
                  (TensorProduct.map LinearMap.id (LinearMap.fst F V₁ V₂) y) +
                TensorProduct.map LinearMap.id (LinearMap.inr F V₁ V₂)
                  (TensorProduct.map LinearMap.id (LinearMap.snd F V₁ V₂) y)) := by abel
            _ = x + y := by rw [hx, hy])
      (LinearMap.ext fun p ↦ Prod.ext
        (Subtype.ext <| by
          change TensorProduct.map LinearMap.id (LinearMap.fst F V₁ V₂)
            (TensorProduct.map LinearMap.id (LinearMap.inl F V₁ V₂) p.1.1 +
              TensorProduct.map LinearMap.id (LinearMap.inr F V₁ V₂) p.2.1) = p.1.1
          rw [map_add]
          have h1 : (TensorProduct.map (LinearMap.id : B →ₗ[F] B) (LinearMap.fst F V₁ V₂) ∘ₗ
              TensorProduct.map LinearMap.id (LinearMap.inl F V₁ V₂)) p.1.1 = p.1.1 := by
            rw [← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.fst_comp_inl,
              TensorProduct.map_id, LinearMap.id_apply]
          have h2 : (TensorProduct.map (LinearMap.id : B →ₗ[F] B) (LinearMap.fst F V₁ V₂) ∘ₗ
              TensorProduct.map LinearMap.id (LinearMap.inr F V₁ V₂)) p.2.1 = 0 := by
            have hz : TensorProduct.map (LinearMap.id : B →ₗ[F] B)
                (LinearMap.fst F V₁ V₂ ∘ₗ LinearMap.inr F V₁ V₂) = 0 := by ext b x; simp
            rw [← TensorProduct.map_comp, LinearMap.id_comp, hz, LinearMap.zero_apply]
          exact (congrArg₂ (· + ·) h1 h2).trans (add_zero _))
        (Subtype.ext <| by
          change TensorProduct.map LinearMap.id (LinearMap.snd F V₁ V₂)
            (TensorProduct.map LinearMap.id (LinearMap.inl F V₁ V₂) p.1.1 +
              TensorProduct.map LinearMap.id (LinearMap.inr F V₁ V₂) p.2.1) = p.2.1
          rw [map_add]
          have h1 : (TensorProduct.map (LinearMap.id : B →ₗ[F] B) (LinearMap.snd F V₁ V₂) ∘ₗ
              TensorProduct.map LinearMap.id (LinearMap.inl F V₁ V₂)) p.1.1 = 0 := by
            have hz : TensorProduct.map (LinearMap.id : B →ₗ[F] B)
                (LinearMap.snd F V₁ V₂ ∘ₗ LinearMap.inl F V₁ V₂) = 0 := by ext b x; simp
            rw [← TensorProduct.map_comp, LinearMap.id_comp, hz, LinearMap.zero_apply]
          have h2 : (TensorProduct.map (LinearMap.id : B →ₗ[F] B) (LinearMap.snd F V₁ V₂) ∘ₗ
              TensorProduct.map LinearMap.id (LinearMap.inr F V₁ V₂)) p.2.1 = p.2.1 := by
            rw [← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.snd_comp_inr,
              TensorProduct.map_id, LinearMap.id_apply]
          exact (congrArg₂ (· + ·) h1 h2).trans (zero_add _)))
  rw [isPeriodAdmissible_iff] at h₁ h₂ ⊢
  refine ⟨inferInstance, ?_⟩
  rw [← e.finrank_eq, Module.finrank_prod, h₁.2, h₂.2, Module.finrank_prod]
end PeriodExactProofs

/-- **Fontaine's Exact Category of `B`-Admissible Representations**: for any period field `B` over
`F` with `MulSemiringAction G B`, `IsPeriodAdmissible B` forms a closed exact category
of `F[G]`-representations. -/
def periodAdmissibleCategory.{u} (F G B : Type*) [Field F] [Group G] [Field B] [Algebra F B]
    [MulSemiringAction G B] [SMulCommClass G F B] : ExactRepCategory.{u} F G where
  carrier := {X : RepObj.{u} F G |
    @IsPeriodAdmissible G F B _ _ _ _ _ _ X.carrier X.addCommGroup X.module
      (@Representation.ofDistribMulAction F G X.carrier _ _ X.addCommGroup.toAddCommMonoid
        X.module X.distribMulAction X.smulCommClass)}
  mem_of_equiv e he hV := isPeriodAdmissible_of_equiv (B := B) e he hV
  mem_sub S hV := (isPeriodAdmissible_sub_and_quot (B := B) S hV).1
  mem_quot S hV := (isPeriodAdmissible_sub_and_quot (B := B) S hV).2
  mem_prod h₁ h₂ := isPeriodAdmissible_prod (B := B) h₁ h₂
  mem_punit := by
    have htriv : Representation.ofDistribMulAction F G PUnit.{u + 1} = 1 := by ext
    change IsPeriodAdmissible B (Representation.ofDistribMulAction F G PUnit.{u + 1})
    rw [htriv]; exact isPeriodAdmissible_trivial B

/-- Definitional equation for membership in `periodAdmissibleCategory`. -/
theorem periodAdmissibleCategory_mem_def.{u} (F G B : Type*) [Field F] [Group G] [Field B]
    [Algebra F B] [MulSemiringAction G B] [SMulCommClass G F B]
    (V : Type u) [AddCommGroup V] [Module F V] [DistribMulAction G V] [SMulCommClass G F V] :
    (periodAdmissibleCategory.{u} F G B).mem V =
      IsPeriodAdmissible B (Representation.ofDistribMulAction F G V) := by rfl

/-- Membership characterization for `periodAdmissibleCategory`. -/
@[simp, grind =] theorem periodAdmissibleCategory_mem_iff.{u} (F G B : Type*) [Field F] [Group G]
    [Field B] [Algebra F B] [MulSemiringAction G B] [SMulCommClass G F B]
    (V : Type u) [AddCommGroup V] [Module F V] [DistribMulAction G V] [SMulCommClass G F V] :
    (periodAdmissibleCategory.{u} F G B).mem V ↔
      IsPeriodAdmissible B (Representation.ofDistribMulAction F G V) := by rfl
end PeriodAdmissibleCategory

/-! ### Section 3: Non-Vacuity and Sharpness Witness -/

section PeriodWitness

@[ext]
private structure RatRepWrap {G : Type*} [Group G] (ρ : Representation ℚ G ℚ) where
  val : ℚ

private instance {G : Type*} [Group G] (ρ : Representation ℚ G ℚ) :
    AddCommGroup (RatRepWrap ρ) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc _ _ _ := RatRepWrap.ext (add_assoc _ _ _)
  zero_add _ := RatRepWrap.ext (zero_add _)
  add_zero _ := RatRepWrap.ext (add_zero _)
  nsmul_zero _ := RatRepWrap.ext (zero_smul ℕ _)
  nsmul_succ _ _ := RatRepWrap.ext (succ_nsmul _ _)
  sub_eq_add_neg _ _ := RatRepWrap.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := RatRepWrap.ext (zero_zsmul _)
  zsmul_succ' _ _ := RatRepWrap.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := RatRepWrap.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := RatRepWrap.ext (neg_add_cancel _)
  add_comm _ _ := RatRepWrap.ext (add_comm _ _)

private instance {G : Type*} [Group G] (ρ : Representation ℚ G ℚ) : Module ℚ (RatRepWrap ρ) where
  smul r x := ⟨r * x.val⟩
  one_smul _ := RatRepWrap.ext (one_mul _)
  mul_smul _ _ _ := RatRepWrap.ext (mul_assoc _ _ _)
  smul_zero _ := RatRepWrap.ext (mul_zero _)
  smul_add _ _ _ := RatRepWrap.ext (mul_add _ _ _)
  add_smul _ _ _ := RatRepWrap.ext (add_mul _ _ _)
  zero_smul _ := RatRepWrap.ext (zero_mul _)

private instance {G : Type*} [Group G] (ρ : Representation ℚ G ℚ) :
    DistribMulAction G (RatRepWrap ρ) where
  smul g x := ⟨ρ g x.val⟩
  one_smul x := RatRepWrap.ext <| by change ρ 1 x.val = x.val; rw [map_one]; rfl
  mul_smul g h x := RatRepWrap.ext <| by change ρ (g * h) x.val = ρ g (ρ h x.val); simp
  smul_zero g := RatRepWrap.ext (map_zero (ρ g))
  smul_add g x y := RatRepWrap.ext (map_add (ρ g) x.val y.val)

private instance {G : Type*} [Group G] (ρ : Representation ℚ G ℚ) :
    SMulCommClass G ℚ (RatRepWrap ρ) where
  smul_comm g r x := RatRepWrap.ext <| by
    change ρ g (r * x.val) = r * ρ g x.val
    simpa [smul_eq_mul] using map_smul (ρ g) r x.val

private lemma conjAct_smulComm_rat : SMulCommClass (ConjAct ℚˣ) ℚ ℚ :=
  ⟨fun g a b ↦ by
    change ((ConjAct.ofConjAct g : ℚˣ) : ℚ) * (a * b) *
        ((ConjAct.ofConjAct g⁻¹ : ℚˣ) : ℚ) =
      a * (((ConjAct.ofConjAct g : ℚˣ) : ℚ) * b * ((ConjAct.ofConjAct g⁻¹ : ℚˣ) : ℚ))
    ring⟩

/-- **Concrete `periodAdmissibleCategory` Witness over `ℚ`**: on `G = ConjAct ℚˣ` acting by
conjugation on `B = ℚ`, `periodAdmissibleCategory ℚ (ConjAct ℚˣ) ℚ` contains a nontrivial
`1`-dimensional admissible representation and excludes a `1`-dimensional non-admissible
representation (via `exists_not_isPeriodAdmissible`). -/
theorem exists_periodAdmissibleCategory_rat_witness :
    ∃ (inst : SMulCommClass (ConjAct ℚˣ) ℚ ℚ) (V_adm V_non : Type)
      (_ : AddCommGroup V_adm) (_ : Module ℚ V_adm)
      (_ : DistribMulAction (ConjAct ℚˣ) V_adm) (_ : SMulCommClass (ConjAct ℚˣ) ℚ V_adm)
      (_ : AddCommGroup V_non) (_ : Module ℚ V_non)
      (_ : DistribMulAction (ConjAct ℚˣ) V_non) (_ : SMulCommClass (ConjAct ℚˣ) ℚ V_non),
      Nontrivial V_adm ∧ Nontrivial V_non ∧
      FiniteDimensional ℚ V_adm ∧ Module.finrank ℚ V_adm = 1 ∧
      FiniteDimensional ℚ V_non ∧ Module.finrank ℚ V_non = 1 ∧
      (@periodAdmissibleCategory.{0} ℚ (ConjAct ℚˣ) ℚ _ _ _ _ _ inst).mem V_adm ∧
      ¬ (@periodAdmissibleCategory.{0} ℚ (ConjAct ℚˣ) ℚ _ _ _ _ _ inst).mem V_non := by
  have _ : SMulCommClass (ConjAct ℚˣ) ℚ ℚ := conjAct_smulComm_rat
  obtain ⟨inst', ρ, hnot⟩ := exists_not_isPeriodAdmissible
  have hinst_eq : inst' = conjAct_smulComm_rat := Subsingleton.elim _ _
  subst hinst_eq
  let e_adm : RatRepWrap (1 : Representation ℚ (ConjAct ℚˣ) ℚ) ≃ₗ[ℚ] ℚ :=
    { toFun := RatRepWrap.val, invFun := RatRepWrap.mk, left_inv := fun ⟨_⟩ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hfd_adm : FiniteDimensional ℚ (RatRepWrap (1 : Representation ℚ (ConjAct ℚˣ) ℚ)) :=
    Module.Finite.equiv e_adm.symm
  have hdim_adm : Module.finrank ℚ (RatRepWrap (1 : Representation ℚ (ConjAct ℚˣ) ℚ)) = 1 := by
    rw [e_adm.finrank_eq, Module.finrank_self]
  let e_non : RatRepWrap ρ ≃ₗ[ℚ] ℚ :=
    { toFun := RatRepWrap.val, invFun := RatRepWrap.mk, left_inv := fun ⟨_⟩ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hfd_non : FiniteDimensional ℚ (RatRepWrap ρ) := Module.Finite.equiv e_non.symm
  have hdim_non : Module.finrank ℚ (RatRepWrap ρ) = 1 := by
    rw [e_non.finrank_eq, Module.finrank_self]
  have htriv_adm :
      (@periodAdmissibleCategory.{0} ℚ (ConjAct ℚˣ) ℚ _ _ _ _ _ conjAct_smulComm_rat).mem
        (RatRepWrap (1 : Representation ℚ (ConjAct ℚˣ) ℚ)) := by
    rw [periodAdmissibleCategory_mem_iff]
    have h1 : Representation.ofDistribMulAction ℚ (ConjAct ℚˣ)
        (RatRepWrap (1 : Representation ℚ (ConjAct ℚˣ) ℚ)) = 1 := by
      ext g x; rfl
    rw [h1]; exact isPeriodAdmissible_trivial ℚ
  have hnon_adm :
      ¬ (@periodAdmissibleCategory.{0} ℚ (ConjAct ℚˣ) ℚ _ _ _ _ _ conjAct_smulComm_rat).mem
        (RatRepWrap ρ) := by
    rw [periodAdmissibleCategory_mem_iff]; intro hadm; apply hnot
    have hcomm : ∀ (g : ConjAct ℚˣ) (z : ℚ ⊗[ℚ] RatRepWrap ρ),
        periodDiagLin ℚ ρ g (TensorProduct.map LinearMap.id e_non.toLinearMap z) =
          TensorProduct.map LinearMap.id e_non.toLinearMap
            (periodDiagLin ℚ (Representation.ofDistribMulAction ℚ (ConjAct ℚˣ) (RatRepWrap ρ))
              g z) := by
      intro g z
      induction z using TensorProduct.inductionOn with
      | tmul b v => rfl
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    have hcomm_symm : ∀ (g : ConjAct ℚˣ) (z : ℚ ⊗[ℚ] ℚ),
        periodDiagLin ℚ (Representation.ofDistribMulAction ℚ (ConjAct ℚˣ) (RatRepWrap ρ)) g
            (TensorProduct.map LinearMap.id e_non.symm.toLinearMap z) =
          TensorProduct.map LinearMap.id e_non.symm.toLinearMap (periodDiagLin ℚ ρ g z) := by
      intro g z
      induction z using TensorProduct.inductionOn with
      | tmul b v => rfl
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    let f1 : fontaineDieudonne ℚ
        (Representation.ofDistribMulAction ℚ (ConjAct ℚˣ) (RatRepWrap ρ)) →ₗ[
        periodFixedField (ConjAct ℚˣ) ℚ ℚ] fontaineDieudonne ℚ ρ :=
      { toFun := fun d ↦ ⟨TensorProduct.map LinearMap.id e_non.toLinearMap d.1,
          fun g ↦ by rw [hcomm g d.1, d.2 g]⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun c d ↦ Subtype.ext <| by
          change TensorProduct.map LinearMap.id e_non.toLinearMap ((c : ℚ) • d.1) =
            (c : ℚ) • TensorProduct.map LinearMap.id e_non.toLinearMap d.1
          induction d.1 using TensorProduct.inductionOn with
          | tmul _ _ => rfl
          | add _ _ hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add] }
    let f2 : fontaineDieudonne ℚ ρ →ₗ[periodFixedField (ConjAct ℚˣ) ℚ ℚ]
        fontaineDieudonne ℚ (Representation.ofDistribMulAction ℚ (ConjAct ℚˣ) (RatRepWrap ρ)) :=
      { toFun := fun d ↦ ⟨TensorProduct.map LinearMap.id e_non.symm.toLinearMap d.1,
          fun g ↦ by rw [hcomm_symm g d.1, d.2 g]⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun c d ↦ Subtype.ext <| by
          change TensorProduct.map LinearMap.id e_non.symm.toLinearMap ((c : ℚ) • d.1) =
            (c : ℚ) • TensorProduct.map LinearMap.id e_non.symm.toLinearMap d.1
          induction d.1 using TensorProduct.inductionOn with
          | tmul _ _ => rfl
          | add _ _ hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add] }
    let eD : fontaineDieudonne ℚ
        (Representation.ofDistribMulAction ℚ (ConjAct ℚˣ) (RatRepWrap ρ)) ≃ₗ[
        periodFixedField (ConjAct ℚˣ) ℚ ℚ] fontaineDieudonne ℚ ρ :=
      LinearEquiv.ofLinearMap f1 f2
        (LinearMap.ext fun d ↦ Subtype.ext <| by
          change (TensorProduct.map LinearMap.id e_non.toLinearMap ∘ₗ
            TensorProduct.map LinearMap.id e_non.symm.toLinearMap) d.1 = d.1
          rw [← TensorProduct.map_comp, LinearMap.id_comp,
            show e_non.toLinearMap ∘ₗ e_non.symm.toLinearMap = LinearMap.id by ext; simp,
            TensorProduct.map_id, LinearMap.id_apply])
        (LinearMap.ext fun d ↦ Subtype.ext <| by
          change (TensorProduct.map LinearMap.id e_non.symm.toLinearMap ∘ₗ
            TensorProduct.map LinearMap.id e_non.toLinearMap) d.1 = d.1
          rw [← TensorProduct.map_comp, LinearMap.id_comp,
            show e_non.symm.toLinearMap ∘ₗ e_non.toLinearMap = LinearMap.id by ext; simp,
            TensorProduct.map_id, LinearMap.id_apply])
    rw [isPeriodAdmissible_iff] at hadm ⊢
    exact ⟨inferInstance, by rw [← eD.finrank_eq, hadm.2, e_non.finrank_eq]⟩
  refine ⟨conjAct_smulComm_rat, RatRepWrap (1 : Representation ℚ (ConjAct ℚˣ) ℚ), RatRepWrap ρ,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congrArg RatRepWrap.val h)⟩⟩,
    ⟨⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congrArg RatRepWrap.val h)⟩⟩,
    hfd_adm, hdim_adm, hfd_non, hdim_non, htriv_adm, hnon_adm⟩

end PeriodWitness

end NumberTheory.CrystallineGMASelmerFitting
