module

public import PaperLib.Algebra.Group.PositiveDegrees.Completion
public import PaperLib.Geometry.ScatteringDiagram.PronilpotentGroup
public import TauCeti.RingTheory.Derivation.Quotient
public import TauCeti.RingTheory.Derivation.TaylorExp

/-!
# Pronilpotent Derivation Automorphism Actions on Completed Graded Algebras

For a commutative $R$-algebra $B = \bigoplus_{m \in \Gamma} B_m$ nonnegatively graded over
`d : PositiveDegrees Γ` (`PaperLib.IsNonnegGrading d ℬ`), `PaperLib.Algebra.Group.PositiveDegrees`
provides the homogeneous degree ideals `PaperLib.PositiveDegrees.gradedIdeal d ℬ k` ($B_{> k}$) and
the inverse-limit completed algebra `↥(PaperLib.PositiveDegrees.truncationLimitSubalgebra d ℬ)`
($\widehat{B}_d = \varprojlim_k B / B_{> k}$).
Over commutative $\mathbb{Q}$-algebras, any homogeneous derivation Lie homomorphism
$\alpha \colon L \to \mathrm{Der}_R(B)$ from a positively $d$-graded Lie $R$-algebra $L$ descends
to nilpotent derivations on $B / B_{> k}$, exponentiates via
`TauCeti.NilpotentBCHGroup.liftAssocUnits` and `Derivation.taylorExp` to compatible BCH actions
$\rho_k \colon \mathrm{Exp}(L_{\le k}) \to \mathrm{Aut}_{R\text{-}\mathrm{Alg}}(B / B_{> k})$,
lifts uniquely along any compatible projection family out of $G$, and specializes to the canonical
pronilpotent action $\widehat{\rho}_\alpha \colon \widehat{G}_d(L) \to
\mathrm{Aut}_{R\text{-}\mathrm{Alg}}(\widehat{B}_d)$ of `TauCeti.PronilpotentGroup d ℒ`.

## Main declarations
* `ScatteringDiagram.isNonnegGrading_of_monoid_eq_top`,
  `ScatteringDiagram.instIsNonnegGradingAddMonoidAlgebraGradeBySubtype`: standard
  `PaperLib.IsNonnegGrading` helpers for full-monoid and submonoid-algebra gradings.
* `ScatteringDiagram.truncatedAlg`, `ScatteringDiagram.algTruncationMap`,
  `ScatteringDiagram.truncationLimitProjAlgHom`, `ScatteringDiagram.liftTruncationLimitAlgHom`:
  finite-order `R`-algebra truncation maps, order-`k` projections, and universal algebra lifts on
  `PaperLib.PositiveDegrees.gradedIdeal` and `PaperLib.PositiveDegrees.truncationLimitSubalgebra`.
* `ScatteringDiagram.derivation_mem_gradedIdeal`,
  `ScatteringDiagram.derivation_mem_gradedIdeal_of_mem_degreeIdeal`,
  `ScatteringDiagram.descendDerivationLieHom`, `ScatteringDiagram.truncatedDerivationLieHom`,
  `ScatteringDiagram.iterate_truncatedDerivationLieHom_succ_eq_zero`: descended derivations and
  nilpotency.
* `ScatteringDiagram.truncatedDerivationAction`,
  `ScatteringDiagram.algTruncationMap_truncatedDerivationAction`,
  `ScatteringDiagram.completedDerivationActionLift`,
  `ScatteringDiagram.truncationLimitProjAlgHom_completedDerivationActionLift_apply`,
  `ScatteringDiagram.completedDerivationActionLift_unique`,
  `ScatteringDiagram.pronilpotentDerivationAction`,
  `ScatteringDiagram.truncationLimitProjAlgHom_pronilpotentDerivationAction_apply`,
  `ScatteringDiagram.pronilpotentDerivationAction_unique`: finite-order, inverse-limit, and direct
  pronilpotent BCH derivation actions.
* `ScatteringDiagram.tropicalVertexLie_toDerivationLieHom_mem_grade`,
  `ScatteringDiagram.natQuadrantDegrees`, `ScatteringDiagram.tropicalNatQuadrantTruncatedAction`,
  `ScatteringDiagram.tropicalNatQuadrantPronilpotentAction`,
  `ScatteringDiagram.tropicalNatQuadrantFirstOrderWallAut_ne_one`,
  `ScatteringDiagram.exists_pronilpotentDerivationAction_ne_one`: tropical specialization and
  witnesses.
-/

@[expose] public section
open scoped DirectSum
namespace ScatteringDiagram
open TauCeti
attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Nonnegative Grading Helpers -/

section NonnegGradingHelpers
variable {N R M : Type*} [AddCommMonoid N] [Semiring R] [AddCommMonoid M] [Module R M]
/-- Any `N`-indexed submodule family is nonnegatively `d`-graded when `d.monoid = ⊤`. -/
theorem isNonnegGrading_of_monoid_eq_top {d : PositiveDegrees N} (hd : d.monoid = ⊤)
    (ℬ : N → Submodule R M) : PaperLib.IsNonnegGrading d ℬ :=
  ⟨fun _ hm ↦ (hm (hd ▸ trivial)).elim⟩
end NonnegGradingHelpers

section MonoidAlgebraGradingInstance
variable {Γ R : Type*} [AddCommMonoid Γ] [CommSemiring R] (d : PositiveDegrees Γ)
/-- Pushing forward `AddMonoidAlgebra R d.monoid` along `d.monoid.subtype` is nonnegatively
`d`-graded. -/
scoped instance instIsNonnegGradingAddMonoidAlgebraGradeBySubtype :
    PaperLib.IsNonnegGrading d (AddMonoidAlgebra.gradeBy R ⇑d.monoid.subtype) where
  eq_bot_of_notMem _ hm := eq_bot_iff.mpr fun f hf ↦ (Submodule.mem_bot R).mpr <| by
    rw [AddMonoidAlgebra.mem_gradeBy_iff] at hf; ext p
    by_cases hp : p ∈ f.coeff.support
    · exact absurd (hf hp ▸ p.2) hm
    · exact Finsupp.notMem_support_iff.mp hp
end MonoidAlgebraGradingInstance

/-! ### 2. Algebra Truncations, Projections, and Universal Lifts -/

section AlgebraTruncation
variable {Γ R B : Type*} [AddCommMonoid Γ] [DecidableEq Γ] [CommRing R] [CommRing B]
  [Algebra R B] (d : PositiveDegrees Γ) (ℬ : Γ → Submodule R B)
  [GradedAlgebra ℬ] [PaperLib.IsNonnegGrading d ℬ]
/-- Order-`k` truncated `R`-algebra $B / B_{> k}$ modulo
`PaperLib.PositiveDegrees.gradedIdeal d ℬ k`. -/
abbrev truncatedAlg (k : ℕ) := B ⧸ PaperLib.PositiveDegrees.gradedIdeal d ℬ k

/-- Surjective transition `R`-algebra homomorphism $B / B_{> l} \to B / B_{> k}$ for $k \le l$. -/
def algTruncationMap {k l : ℕ} (h : k ≤ l) : truncatedAlg d ℬ l →ₐ[R] truncatedAlg d ℬ k :=
  Ideal.Quotient.factorₐ R (PaperLib.PositiveDegrees.gradedIdeal_antitone d ℬ h)

/-- Definitional expansion of `ScatteringDiagram.algTruncationMap`. -/
theorem algTruncationMap_def {k l : ℕ} (h : k ≤ l) :
    algTruncationMap d ℬ h =
      Ideal.Quotient.factorₐ R (PaperLib.PositiveDegrees.gradedIdeal_antitone d ℬ h) := rfl

/-- Action of `algTruncationMap` on quotient residue classes. -/
@[simp, grind =] theorem algTruncationMap_mk {k l : ℕ} (h : k ≤ l) (b : B) :
    algTruncationMap d ℬ h (Ideal.Quotient.mk (PaperLib.PositiveDegrees.gradedIdeal d ℬ l) b) =
      Ideal.Quotient.mk (PaperLib.PositiveDegrees.gradedIdeal d ℬ k) b := rfl

/-- Reflexivity of `algTruncationMap`: the `k ≤ k` transition is the identity. -/
@[simp, grind =] theorem algTruncationMap_refl (k : ℕ) :
    algTruncationMap d ℬ (le_refl k) = AlgHom.id R (truncatedAlg d ℬ k) :=
  Ideal.Quotient.factorₐ_refl (PaperLib.PositiveDegrees.gradedIdeal d ℬ k)

/-- Functorial composition of `algTruncationMap` transitions. -/
@[simp, grind =] theorem algTruncationMap_comp {k l m : ℕ} (hkl : k ≤ l) (hlm : l ≤ m) :
    (algTruncationMap d ℬ hkl).comp (algTruncationMap d ℬ hlm) =
      algTruncationMap d ℬ (hkl.trans hlm) := Ideal.Quotient.factorₐ_comp R _ _

/-- Every transition `algTruncationMap` is surjective. -/
theorem algTruncationMap_surjective {k l : ℕ} (h : k ≤ l) :
    Function.Surjective (algTruncationMap d ℬ h) :=
  Ideal.Quotient.factor_surjective (PaperLib.PositiveDegrees.gradedIdeal_antitone d ℬ h)

/-- Order-`k` `R`-algebra projection homomorphism $\mathrm{proj}_k \colon \widehat{B}_d \to
B / B_{> k}$ out of `↥(PaperLib.PositiveDegrees.truncationLimitSubalgebra d ℬ)`. -/
def truncationLimitProjAlgHom (k : ℕ) :
    ↥(PaperLib.PositiveDegrees.truncationLimitSubalgebra d ℬ) →ₐ[R]
      B ⧸ PaperLib.PositiveDegrees.gradedIdeal d ℬ k :=
  (Pi.evalAlgHom R (fun l : ℕ ↦ B ⧸ PaperLib.PositiveDegrees.gradedIdeal d ℬ l) k).comp
    (PaperLib.PositiveDegrees.truncationLimitSubalgebra d ℬ).val

/-- Definitional expansion of `ScatteringDiagram.truncationLimitProjAlgHom`. -/
theorem truncationLimitProjAlgHom_def (k : ℕ) :
    truncationLimitProjAlgHom d ℬ k =
      (Pi.evalAlgHom R (fun l : ℕ ↦ B ⧸ PaperLib.PositiveDegrees.gradedIdeal d ℬ l) k).comp
        (PaperLib.PositiveDegrees.truncationLimitSubalgebra d ℬ).val := rfl

/-- Evaluation of `truncationLimitProjAlgHom` extracts the `k`-th thread coordinate. -/
theorem truncationLimitProjAlgHom_apply (k : ℕ)
    (s : ↥(PaperLib.PositiveDegrees.truncationLimitSubalgebra d ℬ)) :
    truncationLimitProjAlgHom d ℬ k s = s.1 k := rfl

/-- Compatibility of `truncationLimitProjAlgHom` with `algTruncationMap`. -/
@[simp, grind =] theorem algTruncationMap_truncationLimitProjAlgHom {k l : ℕ} (h : k ≤ l)
    (s : ↥(PaperLib.PositiveDegrees.truncationLimitSubalgebra d ℬ)) :
    algTruncationMap d ℬ h (truncationLimitProjAlgHom d ℬ l s) =
      truncationLimitProjAlgHom d ℬ k s :=
  (PaperLib.PositiveDegrees.mem_truncationLimitSubalgebra_iff d ℬ).mp s.2 h

/-- Elements of `↥(PaperLib.PositiveDegrees.truncationLimitSubalgebra d ℬ)` are determined by
their finite-order `R`-algebra projections. -/
theorem truncationLimitSubalgebra_ext_proj
    {s t : ↥(PaperLib.PositiveDegrees.truncationLimitSubalgebra d ℬ)}
    (h : ∀ k : ℕ, truncationLimitProjAlgHom d ℬ k s = truncationLimitProjAlgHom d ℬ k t) :
    s = t := Subtype.ext (funext h)

/-- Composing `toTruncationLimitAlg` with `truncationLimitProjAlgHom k` is quotient projection. -/
@[simp, grind =] theorem truncationLimitProjAlgHom_toTruncationLimitAlg (k : ℕ) (b : B) :
    truncationLimitProjAlgHom d ℬ k (PaperLib.PositiveDegrees.toTruncationLimitAlg d ℬ b) =
      Ideal.Quotient.mk (PaperLib.PositiveDegrees.gradedIdeal d ℬ k) b :=
  PaperLib.PositiveDegrees.coe_toTruncationLimitAlg_apply d ℬ b k

/-- `↥(PaperLib.PositiveDegrees.truncationLimitSubalgebra d ℬ)` is nontrivial whenever `B` is
nontrivial. -/
scoped instance instNontrivialTruncationLimitSubalgebra [Nontrivial B] :
    Nontrivial ↥(PaperLib.PositiveDegrees.truncationLimitSubalgebra d ℬ) :=
  (PaperLib.PositiveDegrees.toTruncationLimitAlg_injective d ℬ).nontrivial

/-- Universal lift of a compatible family of `R`-algebra homomorphisms into `truncatedAlg d ℬ k`
to the completed graded algebra `↥(PaperLib.PositiveDegrees.truncationLimitSubalgebra d ℬ)`. -/
def liftTruncationLimitAlgHom {C : Type*} [CommSemiring C] [Algebra R C]
    (f : ∀ k : ℕ, C →ₐ[R] truncatedAlg d ℬ k)
    (hf : ∀ ⦃k l : ℕ⦄ (h : k ≤ l) (c : C), algTruncationMap d ℬ h (f l c) = f k c) :
    C →ₐ[R] ↥(PaperLib.PositiveDegrees.truncationLimitSubalgebra d ℬ) :=
  (AlgHom.pi f).codRestrict (PaperLib.PositiveDegrees.truncationLimitSubalgebra d ℬ)
    (fun c ↦ (PaperLib.PositiveDegrees.mem_truncationLimitSubalgebra_iff d ℬ).mpr
      fun _ _ h ↦ hf h c)

/-- Definitional expansion of `ScatteringDiagram.liftTruncationLimitAlgHom`. -/
theorem liftTruncationLimitAlgHom_def {C : Type*} [CommSemiring C] [Algebra R C]
    (f : ∀ k : ℕ, C →ₐ[R] truncatedAlg d ℬ k)
    (hf : ∀ ⦃k l : ℕ⦄ (h : k ≤ l) (c : C), algTruncationMap d ℬ h (f l c) = f k c) :
    liftTruncationLimitAlgHom d ℬ f hf =
      (AlgHom.pi f).codRestrict (PaperLib.PositiveDegrees.truncationLimitSubalgebra d ℬ)
        (fun c ↦ (PaperLib.PositiveDegrees.mem_truncationLimitSubalgebra_iff d ℬ).mpr
          fun _ _ h ↦ hf h c) := rfl

/-- Level-`k` projection of `liftTruncationLimitAlgHom` recovers `f k`. -/
@[simp, grind =] theorem truncationLimitProjAlgHom_liftTruncationLimitAlgHom
    {C : Type*} [CommSemiring C] [Algebra R C]
    (f : ∀ k : ℕ, C →ₐ[R] truncatedAlg d ℬ k)
    (hf : ∀ ⦃k l : ℕ⦄ (h : k ≤ l) (c : C), algTruncationMap d ℬ h (f l c) = f k c)
    (k : ℕ) (c : C) :
    truncationLimitProjAlgHom d ℬ k (liftTruncationLimitAlgHom d ℬ f hf c) = f k c := rfl
end AlgebraTruncation

/-! ### 3. Descended Derivations and Nilpotency on Finite-Order Truncations -/

section TruncatedDerivations
variable {Γ : Type} [AddCommMonoid Γ] [DecidableEq Γ]
  {R B L : Type*} [CommRing R] [CommRing B] [Algebra R B] [LieRing L] [LieAlgebra R L]
  (d : PositiveDegrees Γ) (ℒ : Γ → Submodule R L) (ℬ : Γ → Submodule R B)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ] [GradedAlgebra ℬ] [PaperLib.IsNonnegGrading d ℬ]
private def truncFiltration (k i : ℕ) : Submodule R (truncatedAlg d ℬ k) :=
  (⨆ m : {m : Γ // (i : ℤ) ≤ d.degree m}, ℬ m).map
    (Ideal.Quotient.mkₐ R (PaperLib.PositiveDegrees.gradedIdeal d ℬ k)).toLinearMap

private def filteredEndSubalgebra (k : ℕ) : Subalgebra R (Module.End R (truncatedAlg d ℬ k)) where
  carrier := {f | ∀ (i : ℕ) ⦃u⦄, u ∈ truncFiltration d ℬ k i → f u ∈ truncFiltration d ℬ k i}
  mul_mem' hf hg i _ hu := hf i (hg i hu); one_mem' _ _ hu := hu
  add_mem' hf hg i _ hu := (truncFiltration d ℬ k i).add_mem (hf i hu) (hg i hu)
  zero_mem' i _ _ := (truncFiltration d ℬ k i).zero_mem
  algebraMap_mem' r i _ hu := (truncFiltration d ℬ k i).smul_mem r hu

private def raisingEndIdeal (k : ℕ) : Ideal (filteredEndSubalgebra d ℬ k) where
  carrier := {f | ∀ i ⦃u⦄, u ∈ truncFiltration d ℬ k i → f.1 u ∈ truncFiltration d ℬ k (i + 1)}
  add_mem' hf hg i _ hu := (truncFiltration d ℬ k (i + 1)).add_mem (hf i hu) (hg i hu)
  zero_mem' i _ _ := (truncFiltration d ℬ k (i + 1)).zero_mem
  smul_mem' g _ hf i _ hu := g.2 (i + 1) (hf i hu)

private instance raisingEndIdeal_isTwoSided (k : ℕ) : (raisingEndIdeal d ℬ k).IsTwoSided where
  mul_mem_of_left {_} g hf i _ hu := hf i (g.2 i hu)

private theorem truncFiltration_antitone (k : ℕ) : Antitone (truncFiltration d ℬ k) :=
  fun _ _ hij ↦ Submodule.map_mono <| iSup_le fun m ↦
    le_iSup_of_le ⟨m.1, le_trans (Int.ofNat_le.mpr hij) m.2⟩ le_rfl

private theorem truncFiltration_zero (k : ℕ) : truncFiltration d ℬ k 0 = ⊤ :=
  eq_top_iff.mpr fun u _ ↦ by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective u
    refine Submodule.mem_map.mpr ⟨b, Submodule.iSup_induction _
      (motive := fun x ↦ x ∈ ⨆ m : {m : Γ // (0 : ℤ) ≤ d.degree m}, ℬ m)
      ((DirectSum.Decomposition.isInternal ℬ).submodule_iSup_eq_top ▸ Submodule.mem_top)
      (fun m x hx ↦ ?_) (by simp) (fun _ _ ↦ add_mem), rfl⟩
    by_cases hm : m ∈ d.monoid
    · exact le_iSup (fun m : {m : Γ // (0 : ℤ) ≤ d.degree m} ↦ ℬ m.1) ⟨m, d.degree_nonneg hm⟩ hx
    · rw [PaperLib.IsNonnegGrading.eq_bot_of_notMem (d := d) (ℒ := ℬ) m hm, Submodule.mem_bot] at hx
      exact hx ▸ zero_mem _

private theorem truncFiltration_succ (k : ℕ) : truncFiltration d ℬ k (k + 1) = ⊥ := by
  rw [truncFiltration, Submodule.map_iSup, eq_bot_iff]
  exact iSup_le fun m ↦ Submodule.map_le_iff_le_comap.mpr fun b hb ↦ (Submodule.mem_bot R).mpr <|
    Ideal.Quotient.eq_zero_iff_mem.mpr
      ((PaperLib.PositiveDegrees.mem_gradedIdeal_iff d ℬ).mpr
        (d.le_degreeSubmodule ℬ (by have := m.2; omega) hb))

private theorem mem_pow_raisingEndIdeal_maps (k n : ℕ) {f : filteredEndSubalgebra d ℬ k}
    (hf : f ∈ (raisingEndIdeal d ℬ k) ^ n) (i : ℕ) {u : truncatedAlg d ℬ k}
    (hu : u ∈ truncFiltration d ℬ k i) : f.1 u ∈ truncFiltration d ℬ k (i + n) := by
  induction n generalizing f i u with
  | zero => simpa using f.2 i hu
  | succ n ih =>
    rw [Ideal.IsTwoSided.pow_succ] at hf
    refine Submodule.mul_induction_on hf
      (fun _ hg _ hh ↦ by simpa [Nat.add_assoc] using hg (i + n) (ih hh i hu))
      (fun _ _ hx hy ↦ (truncFiltration d ℬ k (i + (n + 1))).add_mem hx hy)

private theorem raisingEndIdeal_pow_succ_eq_bot (k : ℕ) :
    (raisingEndIdeal d ℬ k) ^ (k + 1) = ⊥ :=
  eq_bot_iff.mpr fun f hf ↦ Ideal.mem_bot.mpr <| Subtype.ext <| LinearMap.ext fun u ↦ by
    have hu : u ∈ truncFiltration d ℬ k 0 := by rw [truncFiltration_zero]; trivial
    have hfu := mem_pow_raisingEndIdeal_maps d ℬ k (k + 1) hf 0 hu
    rwa [zero_add, truncFiltration_succ, Submodule.mem_bot] at hfu

/-- Every homogeneous derivation of a positively `d`-graded Lie algebra preserves every homogeneous
degree ideal `PaperLib.PositiveDegrees.gradedIdeal d ℬ k`. -/
theorem derivation_mem_gradedIdeal (α : L →ₗ⁅R⁆ Derivation R B B)
    (hα : ∀ ⦃n m : Γ⦄ ⦃x : L⦄, x ∈ ℒ n → ∀ ⦃b : B⦄, b ∈ ℬ m → α x b ∈ ℬ (m + n))
    (x : L) {k : ℕ} {b : B} (hb : b ∈ PaperLib.PositiveDegrees.gradedIdeal d ℬ k) :
    α x b ∈ PaperLib.PositiveDegrees.gradedIdeal d ℬ k := by
  rw [PaperLib.PositiveDegrees.mem_gradedIdeal_iff d ℬ] at hb ⊢
  induction x using DirectSum.Decomposition.inductionOn ℒ with
  | zero => simp
  | add _ _ hu hv => simpa using add_mem hu hv
  | @homogeneous n x_n =>
    by_cases hn : n ∈ d.monoid ∧ n ≠ 0
    · have hn_pos : 0 < d.degree n := d.degree_pos hn.1 hn.2
      rw [PositiveDegrees.degreeSubmodule_def] at hb
      refine Submodule.iSup_induction _ (motive := fun y ↦ α x_n.1 y ∈ d.degreeSubmodule ℬ k) hb
        (fun m y hy ↦ d.le_degreeSubmodule ℬ (n := m.1 + n)
          (by have := m.2; rw [map_add]; omega) (hα x_n.2 hy))
        (by simp) (fun _ _ hy hz ↦ by simpa [map_add] using add_mem hy hz)
    · have hx0 : (x_n : L) = 0 := (Submodule.mem_bot R).mp
        (IsPositiveGrading.eq_bot (d := d) (ℒ := ℒ) n (by tauto) ▸ x_n.2)
      simp [hx0]

/-- Any Lie element in `d.degreeIdeal ℒ k` maps all of `B` into
`PaperLib.PositiveDegrees.gradedIdeal d ℬ k` under a homogeneous derivation action on a
nonnegatively `d`-graded algebra. -/
theorem derivation_mem_gradedIdeal_of_mem_degreeIdeal (α : L →ₗ⁅R⁆ Derivation R B B)
    (hα : ∀ ⦃n m : Γ⦄ ⦃x : L⦄, x ∈ ℒ n → ∀ ⦃b : B⦄, b ∈ ℬ m → α x b ∈ ℬ (m + n))
    {k : ℕ} {x : L} (hx : x ∈ d.degreeIdeal ℒ k) (b : B) :
    α x b ∈ PaperLib.PositiveDegrees.gradedIdeal d ℬ k := by
  rw [PaperLib.PositiveDegrees.mem_gradedIdeal_iff d ℬ]
  have hx' : x ∈ d.degreeSubmodule ℒ k := d.degreeIdeal_toSubmodule ℒ k ▸ hx
  rw [PositiveDegrees.degreeSubmodule_def] at hx'
  refine Submodule.iSup_induction _ (motive := fun x ↦ α x b ∈ d.degreeSubmodule ℬ k) hx'
    (fun n x hx ↦ ?_) (by simp) (fun _ _ hx hy ↦ by simpa using add_mem hx hy)
  induction b using DirectSum.Decomposition.inductionOn ℬ with
  | zero => simp
  | add _ _ hu hv => simpa [map_add] using add_mem hu hv
  | @homogeneous m b_m =>
    by_cases hm : m ∈ d.monoid
    · have hm0 : 0 ≤ d.degree m := d.degree_nonneg hm
      exact d.le_degreeSubmodule ℬ (n := m + n.1)
        (by have := n.2; rw [map_add]; omega) (hα hx b_m.2)
    · have hb0 : (b_m : B) = 0 :=
        (Submodule.mem_bot R).mp
          (PaperLib.IsNonnegGrading.eq_bot_of_notMem (d := d) (ℒ := ℬ) m hm ▸ b_m.2)
      simp [hb0]

/-- Lie `R`-algebra homomorphism descending `α : L →ₗ⁅R⁆ Derivation R B B` onto `truncatedAlg d ℬ k`
prior to quotienting `L` by `d.degreeIdeal ℒ k`. -/
def descendDerivationLieHom (α : L →ₗ⁅R⁆ Derivation R B B)
    (hα : ∀ ⦃n m : Γ⦄ ⦃x : L⦄, x ∈ ℒ n → ∀ ⦃b : B⦄, b ∈ ℬ m → α x b ∈ ℬ (m + n))
    (k : ℕ) : L →ₗ⁅R⁆ Derivation R (truncatedAlg d ℬ k) (truncatedAlg d ℬ k) :=
  let mkD (x : L) :=
    (((PaperLib.PositiveDegrees.gradedIdeal d ℬ k).mkQ).compDer (α x)).liftQuotient
      (PaperLib.PositiveDegrees.gradedIdeal d ℬ k) fun b hb ↦ by
        change Ideal.Quotient.mk (PaperLib.PositiveDegrees.gradedIdeal d ℬ k) (α x b) = 0
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (derivation_mem_gradedIdeal d ℒ ℬ α hα x hb)
  have hmk (x : L) (b : B) : mkD x (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (α x b) := by
    rw [Derivation.liftQuotient_mk]; rfl
  { toFun := mkD
    map_add' := fun x y ↦ by
      ext u; obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective u
      rw [add_apply, hmk, hmk, hmk, map_add, add_apply, map_add]
    map_smul' := fun r x ↦ by
      ext u; obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective u
      rw [RingHom.id_apply, smul_apply, hmk, hmk, map_smul, smul_apply,
        ← Ideal.Quotient.mkₐ_eq_mk R, map_smul, Ideal.Quotient.mkₐ_eq_mk]
    map_lie' := fun {x y} ↦ by
      ext u; obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective u
      rw [Derivation.commutator_apply, hmk, hmk, hmk, hmk, hmk, LieHom.map_lie,
        Derivation.commutator_apply, map_sub] }

/-- Definitional expansion of `descendDerivationLieHom`. -/
theorem descendDerivationLieHom_def (α : L →ₗ⁅R⁆ Derivation R B B)
    (hα : ∀ ⦃n m : Γ⦄ ⦃x : L⦄, x ∈ ℒ n → ∀ ⦃b : B⦄, b ∈ ℬ m → α x b ∈ ℬ (m + n))
    (k : ℕ) (x : L) :
    descendDerivationLieHom d ℒ ℬ α hα k x =
      (((PaperLib.PositiveDegrees.gradedIdeal d ℬ k).mkQ).compDer (α x)).liftQuotient
        (PaperLib.PositiveDegrees.gradedIdeal d ℬ k)
        (fun b hb ↦ by
          change Ideal.Quotient.mk (PaperLib.PositiveDegrees.gradedIdeal d ℬ k) (α x b) = 0
          exact Ideal.Quotient.eq_zero_iff_mem.mpr
            (derivation_mem_gradedIdeal d ℒ ℬ α hα x hb)) := rfl

/-- Action of `descendDerivationLieHom` on quotient residue classes in `truncatedAlg d ℬ k`. -/
@[simp, grind =] theorem descendDerivationLieHom_mk (α : L →ₗ⁅R⁆ Derivation R B B)
    (hα : ∀ ⦃n m : Γ⦄ ⦃x : L⦄, x ∈ ℒ n → ∀ ⦃b : B⦄, b ∈ ℬ m → α x b ∈ ℬ (m + n))
    (k : ℕ) (x : L) (b : B) :
    descendDerivationLieHom d ℒ ℬ α hα k x
        (Ideal.Quotient.mk (PaperLib.PositiveDegrees.gradedIdeal d ℬ k) b) =
      Ideal.Quotient.mk (PaperLib.PositiveDegrees.gradedIdeal d ℬ k) (α x b) := by
  rw [descendDerivationLieHom_def, Derivation.liftQuotient_mk]; rfl

/-- Descended Lie `R`-algebra homomorphism
$\alpha_k \colon L_{\le k} \to \mathrm{Der}_R(B / B_{> k})$ at truncation order `k`. -/
def truncatedDerivationLieHom (α : L →ₗ⁅R⁆ Derivation R B B)
    (hα : ∀ ⦃n m : Γ⦄ ⦃x : L⦄, x ∈ ℒ n → ∀ ⦃b : B⦄, b ∈ ℬ m → α x b ∈ ℬ (m + n)) (k : ℕ) :
    d.truncatedLie ℒ k →ₗ⁅R⁆ Derivation R (truncatedAlg d ℬ k) (truncatedAlg d ℬ k) :=
  (d.degreeIdeal ℒ k).liftQ (descendDerivationLieHom d ℒ ℬ α hα k) fun x hx ↦ by
    rw [LieHom.mem_ker]; ext u; obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective u
    rw [descendDerivationLieHom_mk, zero_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact derivation_mem_gradedIdeal_of_mem_degreeIdeal d ℒ ℬ α hα hx b

/-- Definitional expansion of `truncatedDerivationLieHom` on Lie quotient classes. -/
theorem truncatedDerivationLieHom_def (α : L →ₗ⁅R⁆ Derivation R B B)
    (hα : ∀ ⦃n m : Γ⦄ ⦃x : L⦄, x ∈ ℒ n → ∀ ⦃b : B⦄, b ∈ ℬ m → α x b ∈ ℬ (m + n))
    (k : ℕ) (x : L) :
    truncatedDerivationLieHom d ℒ ℬ α hα k (LieSubmodule.Quotient.mk x) =
      descendDerivationLieHom d ℒ ℬ α hα k x := (d.degreeIdeal ℒ k).liftQ_apply _ _ x

/-- Action of `truncatedDerivationLieHom` on Lie and algebra quotient classes. -/
@[simp, grind =] theorem truncatedDerivationLieHom_mk_mk (α : L →ₗ⁅R⁆ Derivation R B B)
    (hα : ∀ ⦃n m : Γ⦄ ⦃x : L⦄, x ∈ ℒ n → ∀ ⦃b : B⦄, b ∈ ℬ m → α x b ∈ ℬ (m + n))
    (k : ℕ) (x : L) (b : B) :
    truncatedDerivationLieHom d ℒ ℬ α hα k (LieSubmodule.Quotient.mk x)
        (Ideal.Quotient.mk (PaperLib.PositiveDegrees.gradedIdeal d ℬ k) b) =
      Ideal.Quotient.mk (PaperLib.PositiveDegrees.gradedIdeal d ℬ k) (α x b) := by
  rw [truncatedDerivationLieHom_def, descendDerivationLieHom_mk]

/-- Transition intertwining for `truncatedDerivationLieHom` across `k ≤ l`. -/
theorem algTruncationMap_truncatedDerivationLieHom (α : L →ₗ⁅R⁆ Derivation R B B)
    (hα : ∀ ⦃n m : Γ⦄ ⦃x : L⦄, x ∈ ℒ n → ∀ ⦃b : B⦄, b ∈ ℬ m → α x b ∈ ℬ (m + n))
    {k l : ℕ} (h : k ≤ l) (y : d.truncatedLie ℒ l) (u : truncatedAlg d ℬ l) :
    algTruncationMap d ℬ h (truncatedDerivationLieHom d ℒ ℬ α hα l y u) =
      truncatedDerivationLieHom d ℒ ℬ α hα k (d.truncationMap ℒ h y)
        (algTruncationMap d ℬ h u) := by
  obtain ⟨x, rfl⟩ := (d.degreeIdeal ℒ l).surjective_mkQ y
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective u
  rw [LieIdeal.mkQ_apply, d.truncationMap_mk, algTruncationMap_mk d,
    truncatedDerivationLieHom_mk_mk, algTruncationMap_mk d, truncatedDerivationLieHom_mk_mk]

private theorem truncatedDerivationLieHom_maps_filtration (α : L →ₗ⁅R⁆ Derivation R B B)
    (hα : ∀ ⦃n m : Γ⦄ ⦃x : L⦄, x ∈ ℒ n → ∀ ⦃b : B⦄, b ∈ ℬ m → α x b ∈ ℬ (m + n))
    (k : ℕ) (y : d.truncatedLie ℒ k) (i : ℕ) {u : truncatedAlg d ℬ k}
    (hu : u ∈ truncFiltration d ℬ k i) :
    truncatedDerivationLieHom d ℒ ℬ α hα k y u ∈ truncFiltration d ℬ k (i + 1) := by
  obtain ⟨x, rfl⟩ := (d.degreeIdeal ℒ k).surjective_mkQ y
  rcases Submodule.mem_map.mp hu with ⟨b, hb, rfl⟩
  rw [LieIdeal.mkQ_apply, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
    truncatedDerivationLieHom_mk_mk, ← Ideal.Quotient.mkₐ_eq_mk R, ← AlgHom.toLinearMap_apply]
  refine Submodule.mem_map_of_mem ?_
  induction x using DirectSum.Decomposition.inductionOn ℒ with
  | zero => simp
  | add _ _ hx₁ hx₂ => simpa using add_mem hx₁ hx₂
  | @homogeneous n x_n =>
    by_cases hn : n ∈ d.monoid ∧ n ≠ 0
    · have hn_pos : 0 < d.degree n := d.degree_pos hn.1 hn.2
      refine Submodule.iSup_induction _
        (motive := fun y ↦ α x_n.1 y ∈ ⨆ m : {m : Γ // ((i + 1 : ℕ) : ℤ) ≤ d.degree m}, ℬ m) hb
        (fun m y hy ↦ le_iSup
          (fun m' : {m' : Γ // ((i + 1 : ℕ) : ℤ) ≤ d.degree m'} ↦ ℬ m'.1)
          ⟨m.1 + n, by have := m.2; rw [map_add]; push_cast; omega⟩ (hα x_n.2 hy))
        (by simp) (fun _ _ hy hz ↦ by simpa [map_add] using add_mem hy hz)
    · have hx0 : (x_n : L) = 0 := (Submodule.mem_bot R).mp
        (IsPositiveGrading.eq_bot (d := d) (ℒ := ℒ) n (by tauto) ▸ x_n.2)
      simp [hx0]

private def truncatedDerivationEndLieHom (α : L →ₗ⁅R⁆ Derivation R B B)
    (hα : ∀ ⦃n m : Γ⦄ ⦃x : L⦄, x ∈ ℒ n → ∀ ⦃b : B⦄, b ∈ ℬ m → α x b ∈ ℬ (m + n))
    (k : ℕ) : d.truncatedLie ℒ k →ₗ⁅R⁆ filteredEndSubalgebra d ℬ k where
  toFun y := ⟨(truncatedDerivationLieHom d ℒ ℬ α hα k y).toLinearMap, fun i _ hu ↦
    truncFiltration_antitone d ℬ k (Nat.le_succ i)
      (truncatedDerivationLieHom_maps_filtration d ℒ ℬ α hα k y i hu)⟩
  map_add' y₁ y₂ := Subtype.ext <| LinearMap.ext fun u ↦
    congrArg (fun D : Derivation R _ _ ↦ D u)
      ((truncatedDerivationLieHom d ℒ ℬ α hα k).map_add y₁ y₂)
  map_smul' r y := Subtype.ext <| LinearMap.ext fun u ↦
    congrArg (fun D : Derivation R _ _ ↦ D u)
      ((truncatedDerivationLieHom d ℒ ℬ α hα k).map_smul r y)
  map_lie' {y₁ y₂} := Subtype.ext <| LinearMap.ext fun u ↦ by
    change (truncatedDerivationLieHom d ℒ ℬ α hα k ⁅y₁, y₂⁆) u =
      (truncatedDerivationLieHom d ℒ ℬ α hα k y₁)
        ((truncatedDerivationLieHom d ℒ ℬ α hα k y₂) u) -
      (truncatedDerivationLieHom d ℒ ℬ α hα k y₂)
        ((truncatedDerivationLieHom d ℒ ℬ α hα k y₁) u)
    rw [LieHom.map_lie, Derivation.commutator_apply]

private theorem truncatedDerivationEndLieHom_mem_raisingEndIdeal (α : L →ₗ⁅R⁆ Derivation R B B)
    (hα : ∀ ⦃n m : Γ⦄ ⦃x : L⦄, x ∈ ℒ n → ∀ ⦃b : B⦄, b ∈ ℬ m → α x b ∈ ℬ (m + n))
    (k : ℕ) (y : d.truncatedLie ℒ k) :
    truncatedDerivationEndLieHom d ℒ ℬ α hα k y ∈ raisingEndIdeal d ℬ k :=
  fun i _ hu ↦ truncatedDerivationLieHom_maps_filtration d ℒ ℬ α hα k y i hu

/-- Every descended derivation on $B / B_{> k}$ vanishes at iterate `k + 1`. -/
theorem iterate_truncatedDerivationLieHom_succ_eq_zero (α : L →ₗ⁅R⁆ Derivation R B B)
    (hα : ∀ ⦃n m : Γ⦄ ⦃x : L⦄, x ∈ ℒ n → ∀ ⦃b : B⦄, b ∈ ℬ m → α x b ∈ ℬ (m + n))
    (k : ℕ) (y : d.truncatedLie ℒ k) (u : truncatedAlg d ℬ k) :
    (⇑(truncatedDerivationLieHom d ℒ ℬ α hα k y))^[k + 1] u = 0 := by
  let f : filteredEndSubalgebra d ℬ k := truncatedDerivationEndLieHom d ℒ ℬ α hα k y
  have hpow : f ^ (k + 1) = 0 := Ideal.mem_bot.mp <| raisingEndIdeal_pow_succ_eq_bot d ℬ k ▸
    Ideal.pow_mem_pow (truncatedDerivationEndLieHom_mem_raisingEndIdeal d ℒ ℬ α hα k y) (k + 1)
  have hpow_end : ((truncatedDerivationLieHom d ℒ ℬ α hα k y).toLinearMap ^ (k + 1)) u = 0 :=
    congrArg (fun (g : filteredEndSubalgebra d ℬ k) ↦ g.1 u) hpow
  rwa [← Derivation.coeFn_coe, ← _root_.pow_apply_eq_iterate]

/-! ### 4. Nilpotent BCH Automorphism Actions and Pronilpotent Group Action -/

section RatDerivationAction
variable [Algebra ℚ R] [Algebra ℚ B] [Module ℚ L]
private noncomputable def truncatedDerivationUnitsHom (α : L →ₗ⁅R⁆ Derivation R B B)
    (hα : ∀ ⦃n m : Γ⦄ ⦃x : L⦄, x ∈ ℒ n → ∀ ⦃b : B⦄, b ∈ ℬ m → α x b ∈ ℬ (m + n))
    (k : ℕ) : NilpotentBCHGroup (d.truncatedLie ℒ k) →* (filteredEndSubalgebra d ℬ k)ˣ :=
  NilpotentBCHGroup.liftAssocUnits (raisingEndIdeal d ℬ k)
    ⟨k + 1, raisingEndIdeal_pow_succ_eq_bot d ℬ k⟩ (truncatedDerivationEndLieHom d ℒ ℬ α hα k)
    (truncatedDerivationEndLieHom_mem_raisingEndIdeal d ℒ ℬ α hα k)

private theorem coe_truncatedDerivationUnitsHom_apply (α : L →ₗ⁅R⁆ Derivation R B B)
    (hα : ∀ ⦃n m : Γ⦄ ⦃x : L⦄, x ∈ ℒ n → ∀ ⦃b : B⦄, b ∈ ℬ m → α x b ∈ ℬ (m + n))
    (k : ℕ) (g : NilpotentBCHGroup (d.truncatedLie ℒ k)) (u : truncatedAlg d ℬ k) :
    (truncatedDerivationUnitsHom d ℒ ℬ α hα k g : filteredEndSubalgebra d ℬ k).1 u =
      ((truncatedDerivationLieHom d ℒ ℬ α hα k g.log).taylorExp
        (fun v ↦ ⟨k + 1,
          iterate_truncatedDerivationLieHom_succ_eq_zero d ℒ ℬ α hα k g.log v⟩)) u := by
  let fS : filteredEndSubalgebra d ℬ k := truncatedDerivationEndLieHom d ℒ ℬ α hα k g.log
  have hnilS : IsNilpotent fS := isNilpotent_apply_of_mapsTo_ideal (raisingEndIdeal d ℬ k)
    ⟨k + 1, raisingEndIdeal_pow_succ_eq_bot d ℬ k⟩ (truncatedDerivationEndLieHom d ℒ ℬ α hα k)
    (truncatedDerivationEndLieHom_mem_raisingEndIdeal d ℒ ℬ α hα k) g.log
  have hmap : (IsNilpotent.exp fS).1 = IsNilpotent.exp fS.1 :=
    IsNilpotent.map_exp hnilS (filteredEndSubalgebra d ℬ k).val
  rw [show (truncatedDerivationUnitsHom d ℒ ℬ α hα k g : filteredEndSubalgebra d ℬ k) =
      IsNilpotent.exp fS from NilpotentBCHGroup.coe_liftAssocUnits _ _ _ _ g, hmap,
    ← Module.End.locallyNilpotentExp_eq_exp fS.1 (hnilS.map (filteredEndSubalgebra d ℬ k).val)]
  exact (Derivation.taylorExp_apply_eq_locallyNilpotentExp _ _ u).symm

/-- Order-`k` nilpotent BCH group action homomorphism
$\rho_k \colon \mathrm{Exp}(L_{\le k}) \to \mathrm{Aut}_{R\text{-}\mathrm{Alg}}(B / B_{> k})$
sending $g$ to the Taylor exponential of $\alpha_k(\log g)$. -/
noncomputable def truncatedDerivationAction (α : L →ₗ⁅R⁆ Derivation R B B)
    (hα : ∀ ⦃n m : Γ⦄ ⦃x : L⦄, x ∈ ℒ n → ∀ ⦃b : B⦄, b ∈ ℬ m → α x b ∈ ℬ (m + n)) (k : ℕ) :
    NilpotentBCHGroup (d.truncatedLie ℒ k) →* (truncatedAlg d ℬ k ≃ₐ[R] truncatedAlg d ℬ k) where
  toFun g :=
    let φ (x : NilpotentBCHGroup (d.truncatedLie ℒ k)) :=
      (truncatedDerivationLieHom d ℒ ℬ α hα k x.log).taylorExp (fun u ↦
        ⟨k + 1, iterate_truncatedDerivationLieHom_succ_eq_zero d ℒ ℬ α hα k x.log u⟩)
    have hcomp {x y : NilpotentBCHGroup (d.truncatedLie ℒ k)} (hxy : x * y = 1) :
        (φ x).comp (φ y) = AlgHom.id R (truncatedAlg d ℬ k) := AlgHom.ext fun u ↦ by
      rw [AlgHom.comp_apply, AlgHom.id_apply,
        ← coe_truncatedDerivationUnitsHom_apply d ℒ ℬ α hα k y u,
        ← coe_truncatedDerivationUnitsHom_apply d ℒ ℬ α hα k x]
      have hu := congrArg (fun z : (filteredEndSubalgebra d ℬ k)ˣ ↦ z.1.1 u)
        ((truncatedDerivationUnitsHom d ℒ ℬ α hα k).map_mul x y)
      rw [hxy, map_one] at hu; exact hu.symm
    AlgEquiv.ofAlgHom (φ g) (φ g⁻¹) (hcomp (mul_inv_cancel g)) (hcomp (inv_mul_cancel g))
  map_one' := by
    ext u
    change ((truncatedDerivationLieHom d ℒ ℬ α hα k
      (1 : NilpotentBCHGroup _).log).taylorExp _) u = u
    simp only [NilpotentBCHGroup.log_one, map_zero, Derivation.taylorExp_zero, AlgHom.id_apply]
  map_mul' g₁ g₂ := by
    ext u
    change ((truncatedDerivationLieHom d ℒ ℬ α hα k (g₁ * g₂).log).taylorExp _) u =
      ((truncatedDerivationLieHom d ℒ ℬ α hα k g₁.log).taylorExp _)
        (((truncatedDerivationLieHom d ℒ ℬ α hα k g₂.log).taylorExp _) u)
    rw [← coe_truncatedDerivationUnitsHom_apply d ℒ ℬ α hα k (g₁ * g₂) u,
      ← coe_truncatedDerivationUnitsHom_apply d ℒ ℬ α hα k g₂ u,
      ← coe_truncatedDerivationUnitsHom_apply d ℒ ℬ α hα k g₁]
    exact congrArg (fun z : (filteredEndSubalgebra d ℬ k)ˣ ↦ z.1.1 u)
      ((truncatedDerivationUnitsHom d ℒ ℬ α hα k).map_mul g₁ g₂)

/-- Underlying `AlgHom` of `truncatedDerivationAction` is `Derivation.taylorExp`. -/
theorem truncatedDerivationAction_toAlgHom (α : L →ₗ⁅R⁆ Derivation R B B)
    (hα : ∀ ⦃n m : Γ⦄ ⦃x : L⦄, x ∈ ℒ n → ∀ ⦃b : B⦄, b ∈ ℬ m → α x b ∈ ℬ (m + n))
    (k : ℕ) (g : NilpotentBCHGroup (d.truncatedLie ℒ k)) :
    (truncatedDerivationAction d ℒ ℬ α hα k g : truncatedAlg d ℬ k →ₐ[R] truncatedAlg d ℬ k) =
      (truncatedDerivationLieHom d ℒ ℬ α hα k g.log).taylorExp
        (fun u ↦ ⟨k + 1,
          iterate_truncatedDerivationLieHom_succ_eq_zero d ℒ ℬ α hα k g.log u⟩) := rfl

/-- Finite-sum expansion of `truncatedDerivationAction` truncated at `k + 1` Taylor terms. -/
theorem truncatedDerivationAction_apply_eq_sum (α : L →ₗ⁅R⁆ Derivation R B B)
    (hα : ∀ ⦃n m : Γ⦄ ⦃x : L⦄, x ∈ ℒ n → ∀ ⦃b : B⦄, b ∈ ℬ m → α x b ∈ ℬ (m + n))
    (k : ℕ) (g : NilpotentBCHGroup (d.truncatedLie ℒ k)) (u : truncatedAlg d ℬ k) :
    truncatedDerivationAction d ℒ ℬ α hα k g u =
      ∑ i ∈ Finset.range (k + 1),
        (Nat.factorial i : ℚ)⁻¹ • (⇑(truncatedDerivationLieHom d ℒ ℬ α hα k g.log))^[i] u :=
  (truncatedDerivationLieHom d ℒ ℬ α hα k g.log).taylorExp_apply_eq_sum _
    (iterate_truncatedDerivationLieHom_succ_eq_zero d ℒ ℬ α hα k g.log u)

/-- Inverse algebra equivalence of `truncatedDerivationAction` corresponds to `g⁻¹`. -/
@[simp, grind =] theorem truncatedDerivationAction_symm (α : L →ₗ⁅R⁆ Derivation R B B)
    (hα : ∀ ⦃n m : Γ⦄ ⦃x : L⦄, x ∈ ℒ n → ∀ ⦃b : B⦄, b ∈ ℬ m → α x b ∈ ℬ (m + n))
    (k : ℕ) (g : NilpotentBCHGroup (d.truncatedLie ℒ k)) :
    (truncatedDerivationAction d ℒ ℬ α hα k g).symm =
      truncatedDerivationAction d ℒ ℬ α hα k g⁻¹ :=
  ((truncatedDerivationAction d ℒ ℬ α hα k).map_inv g).symm

/-- Compatibility of `truncatedDerivationAction` with truncation transitions for `k ≤ l`. -/
theorem algTruncationMap_truncatedDerivationAction (α : L →ₗ⁅R⁆ Derivation R B B)
    (hα : ∀ ⦃n m : Γ⦄ ⦃x : L⦄, x ∈ ℒ n → ∀ ⦃b : B⦄, b ∈ ℬ m → α x b ∈ ℬ (m + n))
    {k l : ℕ} (h : k ≤ l) (g : NilpotentBCHGroup (d.truncatedLie ℒ l))
    (u : truncatedAlg d ℬ l) :
    algTruncationMap d ℬ h (truncatedDerivationAction d ℒ ℬ α hα l g u) =
      truncatedDerivationAction d ℒ ℬ α hα k (NilpotentBCHGroup.map (d.truncationMap ℒ h) g)
        (algTruncationMap d ℬ h u) :=
  Derivation.map_taylorExp _ _ _ _ (algTruncationMap d ℬ h)
    (algTruncationMap_truncatedDerivationLieHom d ℒ ℬ α hα h g.log) u

/-- Inverse-limit algebra-automorphism homomorphism
$G \to \mathrm{Aut}_{R\text{-}\mathrm{Alg}}(\widehat{B}_d)$ on
`↥(PaperLib.PositiveDegrees.truncationLimitSubalgebra d ℬ)` induced by any group `G` equipped with
compatible projections `π : ∀ k, G →* NilpotentBCHGroup (d.truncatedLie ℒ k)`. -/
noncomputable def completedDerivationActionLift {G : Type*} [Group G]
    (α : L →ₗ⁅R⁆ Derivation R B B)
    (hα : ∀ ⦃n m : Γ⦄ ⦃x : L⦄, x ∈ ℒ n → ∀ ⦃b : B⦄, b ∈ ℬ m → α x b ∈ ℬ (m + n))
    (π : ∀ k : ℕ, G →* NilpotentBCHGroup (d.truncatedLie ℒ k))
    (hπ : ∀ ⦃k l : ℕ⦄ (h : k ≤ l),
      (NilpotentBCHGroup.map (d.truncationMap ℒ h)).comp (π l) = π k) :
    G →* (↥(PaperLib.PositiveDegrees.truncationLimitSubalgebra d ℬ) ≃ₐ[R]
      ↥(PaperLib.PositiveDegrees.truncationLimitSubalgebra d ℬ)) where
  toFun g :=
    let mkEnd (x : G) :
        ↥(PaperLib.PositiveDegrees.truncationLimitSubalgebra d ℬ) →ₐ[R]
          ↥(PaperLib.PositiveDegrees.truncationLimitSubalgebra d ℬ) :=
      liftTruncationLimitAlgHom d ℬ
        (fun k ↦ (truncatedDerivationAction d ℒ ℬ α hα k (π k x) :
          truncatedAlg d ℬ k →ₐ[R] truncatedAlg d ℬ k).comp
            (truncationLimitProjAlgHom d ℬ k))
        (fun k l h s ↦ by
          simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
            algTruncationMap_truncatedDerivationAction,
            algTruncationMap_truncationLimitProjAlgHom d]
          rw [show NilpotentBCHGroup.map (d.truncationMap ℒ h) (π l x) = π k x from
            DFunLike.congr_fun (hπ h) x])
    have hcomp {x y : G} (hxy : x * y = 1) :
        (mkEnd x).comp (mkEnd y) =
          AlgHom.id R ↥(PaperLib.PositiveDegrees.truncationLimitSubalgebra d ℬ) :=
      AlgHom.ext fun s ↦ truncationLimitSubalgebra_ext_proj d ℬ fun k ↦ by
        simp only [mkEnd, AlgHom.comp_apply, AlgHom.id_apply,
          truncationLimitProjAlgHom_liftTruncationLimitAlgHom d, AlgEquiv.coe_toAlgHom]
        rw [← AlgEquiv.mul_apply, ← (truncatedDerivationAction d ℒ ℬ α hα k).map_mul,
          ← (π k).map_mul, hxy, map_one, map_one, AlgEquiv.one_apply]
    AlgEquiv.ofAlgHom (mkEnd g) (mkEnd g⁻¹) (hcomp (mul_inv_cancel g)) (hcomp (inv_mul_cancel g))
  map_one' := AlgEquiv.ext fun s ↦ truncationLimitSubalgebra_ext_proj d ℬ fun k ↦ by
    change truncatedDerivationAction d ℒ ℬ α hα k (π k 1) (truncationLimitProjAlgHom d ℬ k s) =
      truncationLimitProjAlgHom d ℬ k s
    rw [map_one, map_one, AlgEquiv.one_apply]
  map_mul' g₁ g₂ := AlgEquiv.ext fun s ↦ truncationLimitSubalgebra_ext_proj d ℬ fun k ↦ by
    change truncatedDerivationAction d ℒ ℬ α hα k (π k (g₁ * g₂))
        (truncationLimitProjAlgHom d ℬ k s) =
      truncatedDerivationAction d ℒ ℬ α hα k (π k g₁)
        (truncatedDerivationAction d ℒ ℬ α hα k (π k g₂) (truncationLimitProjAlgHom d ℬ k s))
    rw [map_mul, map_mul, AlgEquiv.mul_apply]

/-- Underlying `AlgHom` of `completedDerivationActionLift` is `liftTruncationLimitAlgHom` of the
levelwise `truncatedDerivationAction` endomorphisms. -/
theorem completedDerivationActionLift_toAlgHom {G : Type*} [Group G]
    (α : L →ₗ⁅R⁆ Derivation R B B)
    (hα : ∀ ⦃n m : Γ⦄ ⦃x : L⦄, x ∈ ℒ n → ∀ ⦃b : B⦄, b ∈ ℬ m → α x b ∈ ℬ (m + n))
    (π : ∀ k : ℕ, G →* NilpotentBCHGroup (d.truncatedLie ℒ k))
    (hπ : ∀ ⦃k l : ℕ⦄ (h : k ≤ l),
      (NilpotentBCHGroup.map (d.truncationMap ℒ h)).comp (π l) = π k) (g : G) :
    (completedDerivationActionLift d ℒ ℬ α hα π hπ g :
      ↥(PaperLib.PositiveDegrees.truncationLimitSubalgebra d ℬ) →ₐ[R]
        ↥(PaperLib.PositiveDegrees.truncationLimitSubalgebra d ℬ)) =
      liftTruncationLimitAlgHom d ℬ
        (fun k ↦ (truncatedDerivationAction d ℒ ℬ α hα k (π k g) :
          truncatedAlg d ℬ k →ₐ[R] truncatedAlg d ℬ k).comp
            (truncationLimitProjAlgHom d ℬ k))
        (fun k l h _ ↦ by
          simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
            algTruncationMap_truncatedDerivationAction,
            algTruncationMap_truncationLimitProjAlgHom d]
          rw [show NilpotentBCHGroup.map (d.truncationMap ℒ h) (π l g) = π k g from
            DFunLike.congr_fun (hπ h) g]) := rfl

/-- Projection formula characterizing `completedDerivationActionLift` at every cutoff order `k`. -/
@[simp, grind =] theorem truncationLimitProjAlgHom_completedDerivationActionLift_apply
    {G : Type*} [Group G] (α : L →ₗ⁅R⁆ Derivation R B B)
    (hα : ∀ ⦃n m : Γ⦄ ⦃x : L⦄, x ∈ ℒ n → ∀ ⦃b : B⦄, b ∈ ℬ m → α x b ∈ ℬ (m + n))
    (π : ∀ k : ℕ, G →* NilpotentBCHGroup (d.truncatedLie ℒ k))
    (hπ : ∀ ⦃k l : ℕ⦄ (h : k ≤ l),
      (NilpotentBCHGroup.map (d.truncationMap ℒ h)).comp (π l) = π k)
    (k : ℕ) (g : G) (s : ↥(PaperLib.PositiveDegrees.truncationLimitSubalgebra d ℬ)) :
    truncationLimitProjAlgHom d ℬ k (completedDerivationActionLift d ℒ ℬ α hα π hπ g s) =
      truncatedDerivationAction d ℒ ℬ α hα k (π k g) (truncationLimitProjAlgHom d ℬ k s) := rfl

/-- Inverse algebra equivalence of `completedDerivationActionLift` corresponds to `g⁻¹`. -/
@[simp, grind =] theorem completedDerivationActionLift_symm {G : Type*} [Group G]
    (α : L →ₗ⁅R⁆ Derivation R B B)
    (hα : ∀ ⦃n m : Γ⦄ ⦃x : L⦄, x ∈ ℒ n → ∀ ⦃b : B⦄, b ∈ ℬ m → α x b ∈ ℬ (m + n))
    (π : ∀ k : ℕ, G →* NilpotentBCHGroup (d.truncatedLie ℒ k))
    (hπ : ∀ ⦃k l : ℕ⦄ (h : k ≤ l),
      (NilpotentBCHGroup.map (d.truncationMap ℒ h)).comp (π l) = π k) (g : G) :
    (completedDerivationActionLift d ℒ ℬ α hα π hπ g).symm =
      completedDerivationActionLift d ℒ ℬ α hα π hπ g⁻¹ :=
  ((completedDerivationActionLift d ℒ ℬ α hα π hπ).map_inv g).symm

/-- Uniqueness of the inverse-limit derivation action homomorphism from its projections. -/
theorem completedDerivationActionLift_unique {G : Type*} [Group G]
    (α : L →ₗ⁅R⁆ Derivation R B B)
    (hα : ∀ ⦃n m : Γ⦄ ⦃x : L⦄, x ∈ ℒ n → ∀ ⦃b : B⦄, b ∈ ℬ m → α x b ∈ ℬ (m + n))
    (π : ∀ k : ℕ, G →* NilpotentBCHGroup (d.truncatedLie ℒ k))
    (hπ : ∀ ⦃k l : ℕ⦄ (h : k ≤ l),
      (NilpotentBCHGroup.map (d.truncationMap ℒ h)).comp (π l) = π k)
    (ρ : G →* (↥(PaperLib.PositiveDegrees.truncationLimitSubalgebra d ℬ) ≃ₐ[R]
      ↥(PaperLib.PositiveDegrees.truncationLimitSubalgebra d ℬ)))
    (hρ : ∀ (k : ℕ) (g : G) (s : ↥(PaperLib.PositiveDegrees.truncationLimitSubalgebra d ℬ)),
      truncationLimitProjAlgHom d ℬ k (ρ g s) =
        truncatedDerivationAction d ℒ ℬ α hα k (π k g) (truncationLimitProjAlgHom d ℬ k s)) :
    ρ = completedDerivationActionLift d ℒ ℬ α hα π hπ := by
  ext g s : 2
  exact truncationLimitSubalgebra_ext_proj d ℬ fun k ↦
    (hρ k g s).trans
      (truncationLimitProjAlgHom_completedDerivationActionLift_apply d ℒ ℬ α hα π hπ k g s).symm

section PronilpotentDerivationAction
variable [IsScalarTower ℚ R L]
/-- Canonical pronilpotent algebra-automorphism action
$\widehat{\rho}_\alpha \colon \widehat{G}_d(L) \to
\mathrm{Aut}_{R\text{-}\mathrm{Alg}}(\widehat{B}_d)$
of `PronilpotentGroup d ℒ` on `↥(PaperLib.PositiveDegrees.truncationLimitSubalgebra d ℬ)`. -/
noncomputable def pronilpotentDerivationAction (α : L →ₗ⁅R⁆ Derivation R B B)
    (hα : ∀ ⦃n m : Γ⦄ ⦃x : L⦄, x ∈ ℒ n → ∀ ⦃b : B⦄, b ∈ ℬ m → α x b ∈ ℬ (m + n)) :
    PronilpotentGroup d ℒ →*
      (↥(PaperLib.PositiveDegrees.truncationLimitSubalgebra d ℬ) ≃ₐ[R]
        ↥(PaperLib.PositiveDegrees.truncationLimitSubalgebra d ℬ)) :=
  completedDerivationActionLift d ℒ ℬ α hα
    (fun k ↦ CompletedGroup.projection (F := pronilpotentGroupTower d ℒ) k)
    (fun k l h ↦ MonoidHom.ext fun g ↦
      CompletedGroup.map_projection (F := pronilpotentGroupTower d ℒ) k l h g)

/-- Definitional expansion of `pronilpotentDerivationAction`. -/
theorem pronilpotentDerivationAction_def (α : L →ₗ⁅R⁆ Derivation R B B)
    (hα : ∀ ⦃n m : Γ⦄ ⦃x : L⦄, x ∈ ℒ n → ∀ ⦃b : B⦄, b ∈ ℬ m → α x b ∈ ℬ (m + n)) :
    pronilpotentDerivationAction d ℒ ℬ α hα =
      completedDerivationActionLift d ℒ ℬ α hα
        (fun k ↦ CompletedGroup.projection (F := pronilpotentGroupTower d ℒ) k)
        (fun k l h ↦ MonoidHom.ext fun g ↦
          CompletedGroup.map_projection (F := pronilpotentGroupTower d ℒ) k l h g) := rfl

/-- Level-`k` projection formula characterizing `pronilpotentDerivationAction` via
`truncatedDerivationAction` and `CompletedGroup.projection`. -/
@[simp, grind =] theorem truncationLimitProjAlgHom_pronilpotentDerivationAction_apply
    (α : L →ₗ⁅R⁆ Derivation R B B)
    (hα : ∀ ⦃n m : Γ⦄ ⦃x : L⦄, x ∈ ℒ n → ∀ ⦃b : B⦄, b ∈ ℬ m → α x b ∈ ℬ (m + n))
    (k : ℕ) (g : PronilpotentGroup d ℒ)
    (s : ↥(PaperLib.PositiveDegrees.truncationLimitSubalgebra d ℬ)) :
    truncationLimitProjAlgHom d ℬ k (pronilpotentDerivationAction d ℒ ℬ α hα g s) =
      truncatedDerivationAction d ℒ ℬ α hα k
        (CompletedGroup.projection (F := pronilpotentGroupTower d ℒ) k g)
        (truncationLimitProjAlgHom d ℬ k s) := rfl

/-- Inverse algebra equivalence of `pronilpotentDerivationAction` corresponds to `g⁻¹`. -/
@[simp, grind =] theorem pronilpotentDerivationAction_symm
    (α : L →ₗ⁅R⁆ Derivation R B B)
    (hα : ∀ ⦃n m : Γ⦄ ⦃x : L⦄, x ∈ ℒ n → ∀ ⦃b : B⦄, b ∈ ℬ m → α x b ∈ ℬ (m + n))
    (g : PronilpotentGroup d ℒ) :
    (pronilpotentDerivationAction d ℒ ℬ α hα g).symm =
      pronilpotentDerivationAction d ℒ ℬ α hα g⁻¹ :=
  ((pronilpotentDerivationAction d ℒ ℬ α hα).map_inv g).symm

/-- Uniqueness of the pronilpotent derivation action homomorphism on
`↥(PaperLib.PositiveDegrees.truncationLimitSubalgebra d ℬ)` from its finite-order projections. -/
theorem pronilpotentDerivationAction_unique
    (α : L →ₗ⁅R⁆ Derivation R B B)
    (hα : ∀ ⦃n m : Γ⦄ ⦃x : L⦄, x ∈ ℒ n → ∀ ⦃b : B⦄, b ∈ ℬ m → α x b ∈ ℬ (m + n))
    (ρ : PronilpotentGroup d ℒ →*
      (↥(PaperLib.PositiveDegrees.truncationLimitSubalgebra d ℬ) ≃ₐ[R]
        ↥(PaperLib.PositiveDegrees.truncationLimitSubalgebra d ℬ)))
    (hρ : ∀ (k : ℕ) (g : PronilpotentGroup d ℒ)
        (s : ↥(PaperLib.PositiveDegrees.truncationLimitSubalgebra d ℬ)),
      truncationLimitProjAlgHom d ℬ k (ρ g s) =
        truncatedDerivationAction d ℒ ℬ α hα k
          (CompletedGroup.projection (F := pronilpotentGroupTower d ℒ) k g)
          (truncationLimitProjAlgHom d ℬ k s)) :
    ρ = pronilpotentDerivationAction d ℒ ℬ α hα :=
  completedDerivationActionLift_unique d ℒ ℬ α hα _ _ ρ hρ
end PronilpotentDerivationAction
end RatDerivationAction
end TruncatedDerivations

/-! ### 5. Tropical Vertex Specialization and Nontriviality Witnesses -/

section TropicalAndWitnesses
/-- The canonical derivation representation of `TropicalVertexLie R Γ P` on `AddMonoidAlgebra R Γ`
shifts homogeneous pieces additively: `toDerivationLieHom P x` maps `grade R m` into
`grade R (m + n)` whenever `x ∈ tropicalVertexGrade R Γ P n`. -/
theorem tropicalVertexLie_toDerivationLieHom_mem_grade {R Γ : Type*} [CommRing R] [AddCommMonoid Γ]
    (P : AddSubmonoid Γ) {n m : Γ} {x : TropicalVertexLie R Γ P}
    (hx : x ∈ tropicalVertexGrade R Γ P n) {b : AddMonoidAlgebra R Γ}
    (hb : b ∈ AddMonoidAlgebra.grade R m) :
    TropicalVertexLie.toDerivationLieHom P x b ∈ AddMonoidAlgebra.grade R (m + n) := by
  rcases mem_logDerivationLieGrade_iff.mp (mem_tropicalVertexGrade_iff.mp hx) with ⟨φ, hφ⟩
  rw [TropicalVertexLie.toDerivationLieHom_apply, ← hφ,
    LogDerivationLie.toDerivationLieHom_ofHomogeneous]
  exact logDerivation_mem_grade n φ hb

/-- Coordinate-sum positive degree data on the natural quadrant `ℕ × ℕ` with `monoid = ⊤`. -/
def natQuadrantDegrees : PositiveDegrees (ℕ × ℕ) where
  monoid := ⊤
  degree :=
    { toFun := fun p ↦ (p.1 + p.2 : ℤ)
      map_zero' := by simp
      map_add' := fun p q ↦ by dsimp; omega }
  degree_pos {p} _ hne := by
    have hp : p.1 ≠ 0 ∨ p.2 ≠ 0 := by by_contra! h; exact hne (Prod.ext h.1 h.2)
    dsimp; omega
  finite_le k := by
    refine ((Set.finite_Iic k).prod (Set.finite_Iic k)).subset ?_
    rintro ⟨a, b⟩ ⟨-, hk⟩; dsimp at hk
    exact ⟨Set.mem_Iic.mpr (by omega), Set.mem_Iic.mpr (by omega)⟩

/-- Support submonoid of `natQuadrantDegrees` is `⊤`. -/
@[simp, grind =] theorem natQuadrantDegrees_monoid : natQuadrantDegrees.monoid = ⊤ := rfl

/-- Degree functional of `natQuadrantDegrees` sums coordinates `(p.1 + p.2 : ℤ)`. -/
@[simp, grind =] theorem natQuadrantDegrees_degree (p : ℕ × ℕ) :
    natQuadrantDegrees.degree p = (p.1 + p.2 : ℤ) := rfl

/-- `TropicalVertexLie R (ℕ × ℕ) ⊤` is positively graded over `natQuadrantDegrees`. -/
scoped instance instIsPositiveGradingTropicalNatQuadrant (R : Type*) [CommRing R] :
    IsPositiveGrading natQuadrantDegrees (tropicalVertexGrade R (ℕ × ℕ) ⊤) :=
  ⟨fun n hn ↦ tropicalVertexGrade_eq_bot_of_not_mem_or_eq_zero n hn⟩

/-- `AddMonoidAlgebra.grade R` on `AddMonoidAlgebra R (ℕ × ℕ)` is nonnegatively graded over
`natQuadrantDegrees`. -/
scoped instance instIsNonnegGradingNatQuadrant (R : Type*) [CommSemiring R] :
    PaperLib.IsNonnegGrading natQuadrantDegrees
      (AddMonoidAlgebra.grade R : ℕ × ℕ → Submodule R (AddMonoidAlgebra R (ℕ × ℕ))) :=
  isNonnegGrading_of_monoid_eq_top rfl _

/-- Specialization of `truncatedDerivationAction` to `TropicalVertexLie R (ℕ × ℕ) ⊤`. -/
noncomputable def tropicalNatQuadrantTruncatedAction (R : Type*) [CommRing R] [Algebra ℚ R]
    (k : ℕ) :=
  truncatedDerivationAction natQuadrantDegrees (tropicalVertexGrade R (ℕ × ℕ) ⊤)
    (AddMonoidAlgebra.grade R : ℕ × ℕ → Submodule R (AddMonoidAlgebra R (ℕ × ℕ)))
    (TropicalVertexLie.toDerivationLieHom ⊤)
    (fun _ _ _ hx _ hb ↦ tropicalVertexLie_toDerivationLieHom_mem_grade ⊤ hx hb) k

/-- Definitional expansion of `tropicalNatQuadrantTruncatedAction`. -/
theorem tropicalNatQuadrantTruncatedAction_def (R : Type*) [CommRing R] [Algebra ℚ R] (k : ℕ) :
    tropicalNatQuadrantTruncatedAction R k =
      truncatedDerivationAction natQuadrantDegrees (tropicalVertexGrade R (ℕ × ℕ) ⊤)
        (AddMonoidAlgebra.grade R : ℕ × ℕ → Submodule R (AddMonoidAlgebra R (ℕ × ℕ)))
        (TropicalVertexLie.toDerivationLieHom ⊤)
        (fun _ _ _ hx _ hb ↦ tropicalVertexLie_toDerivationLieHom_mem_grade ⊤ hx hb) k := rfl

/-- Specialization of `pronilpotentDerivationAction` to `TropicalVertexLie R (ℕ × ℕ) ⊤` acting on
the completed graded algebra of `AddMonoidAlgebra R (ℕ × ℕ)`. -/
noncomputable def tropicalNatQuadrantPronilpotentAction (R : Type*) [CommRing R] [Algebra ℚ R] :=
  pronilpotentDerivationAction natQuadrantDegrees (tropicalVertexGrade R (ℕ × ℕ) ⊤)
    (AddMonoidAlgebra.grade R : ℕ × ℕ → Submodule R (AddMonoidAlgebra R (ℕ × ℕ)))
    (TropicalVertexLie.toDerivationLieHom ⊤)
    (fun _ _ _ hx _ hb ↦ tropicalVertexLie_toDerivationLieHom_mem_grade ⊤ hx hb)

/-- Definitional expansion of `tropicalNatQuadrantPronilpotentAction`. -/
theorem tropicalNatQuadrantPronilpotentAction_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    tropicalNatQuadrantPronilpotentAction R =
      pronilpotentDerivationAction natQuadrantDegrees (tropicalVertexGrade R (ℕ × ℕ) ⊤)
        (AddMonoidAlgebra.grade R : ℕ × ℕ → Submodule R (AddMonoidAlgebra R (ℕ × ℕ)))
        (TropicalVertexLie.toDerivationLieHom ⊤)
        (fun _ _ _ hx _ hb ↦ tropicalVertexLie_toDerivationLieHom_mem_grade ⊤ hx hb) := rfl

/-- Active non-identity automorphism witness at truncation order `k = 2` on `ℚ[ℕ × ℕ]`. -/
theorem tropicalNatQuadrantFirstOrderWallAut_ne_one :
    ∃ g : NilpotentBCHGroup
        (natQuadrantDegrees.truncatedLie (tropicalVertexGrade ℚ (ℕ × ℕ) ⊤) 2),
      tropicalNatQuadrantTruncatedAction ℚ 2 g ≠ 1 := by
  let φ : ℕ × ℕ →+ ℚ := (Nat.castAddMonoidHom ℚ).comp (AddMonoidHom.snd ℕ ℕ)
  let x : TropicalVertexLie ℚ (ℕ × ℕ) ⊤ :=
    TropicalVertexLie.ofHomogeneous ((1 : ℕ), (0 : ℕ)) (AddSubmonoid.mem_top _)
      (by decide) φ (by simp [φ])
  let g : NilpotentBCHGroup
      (natQuadrantDegrees.truncatedLie (tropicalVertexGrade ℚ (ℕ × ℕ) ⊤) 2) :=
    NilpotentBCHGroup.exp (LieSubmodule.Quotient.mk x)
  refine ⟨g, fun h1 ↦ ?_⟩
  let ℬ : ℕ × ℕ → Submodule ℚ (AddMonoidAlgebra ℚ (ℕ × ℕ)) := AddMonoidAlgebra.grade ℚ
  let I := PaperLib.PositiveDegrees.gradedIdeal natQuadrantDegrees ℬ 2
  let u : truncatedAlg natQuadrantDegrees ℬ 2 :=
    Ideal.Quotient.mk I (AddMonoidAlgebra.single (0, 1) (1 : ℚ))
  have happ : tropicalNatQuadrantTruncatedAction ℚ 2 g u = u := by rw [h1, AlgEquiv.one_apply]
  have hsum := truncatedDerivationAction_apply_eq_sum natQuadrantDegrees
    (tropicalVertexGrade ℚ (ℕ × ℕ) ⊤) ℬ (TropicalVertexLie.toDerivationLieHom ⊤)
    (fun _ _ _ hx _ hb ↦ tropicalVertexLie_toDerivationLieHom_mem_grade ⊤ hx hb) 2 g u
  change tropicalNatQuadrantTruncatedAction ℚ 2 g u = _ at hsum
  let D := truncatedDerivationLieHom natQuadrantDegrees (tropicalVertexGrade ℚ (ℕ × ℕ) ⊤) ℬ
    (TropicalVertexLie.toDerivationLieHom ⊤)
    (fun _ _ _ hx _ hb ↦ tropicalVertexLie_toDerivationLieHom_mem_grade ⊤ hx hb) 2 g.log
  have hD1 : D u = Ideal.Quotient.mk I (AddMonoidAlgebra.single (1, 1) (1 : ℚ)) := by
    dsimp only [D, g, x, u, I]
    rw [NilpotentBCHGroup.log_exp, truncatedDerivationLieHom_mk_mk,
      TropicalVertexLie.toDerivationLieHom_ofHomogeneous, logDerivation_single]
    have hφ : φ (0, 1) = 1 := by simp [φ]
    rw [hφ, mul_one]; rfl
  have hD2 : D (D u) = 0 := by
    rw [hD1]; dsimp only [D, g, x, I]
    rw [NilpotentBCHGroup.log_exp, truncatedDerivationLieHom_mk_mk,
      TropicalVertexLie.toDerivationLieHom_ofHomogeneous, logDerivation_single,
      Ideal.Quotient.eq_zero_iff_mem, PaperLib.PositiveDegrees.mem_gradedIdeal_iff]
    exact natQuadrantDegrees.le_degreeSubmodule ℬ (n := (2, 1)) (by decide)
      (AddMonoidAlgebra.single_mem_grade (2, 1) _)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Function.iterate_zero_apply, Function.iterate_one, Function.iterate_succ_apply',
    Function.iterate_one] at hsum
  change tropicalNatQuadrantTruncatedAction ℚ 2 g u =
    ((0 : ℕ).factorial : ℚ)⁻¹ • u + ((1 : ℕ).factorial : ℚ)⁻¹ • D u +
      ((2 : ℕ).factorial : ℚ)⁻¹ • D (D u) at hsum
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    Nat.factorial_one, hD2, smul_zero, add_zero] at hsum
  rw [happ] at hsum
  have hDu0 : D u = 0 := by simpa [add_sub_cancel_left] using (congrArg (· - u) hsum).symm
  rw [hD1, Ideal.Quotient.eq_zero_iff_mem,
    PaperLib.PositiveDegrees.mem_gradedIdeal_iff natQuadrantDegrees ℬ] at hDu0
  have hmem := (natQuadrantDegrees.mem_degreeSubmodule_iff ℬ).mp hDu0 (1, 1) (by decide)
  rw [DirectSum.decompose_of_mem_same ℬ (AddMonoidAlgebra.single_mem_grade (1, 1) (1 : ℚ))] at hmem
  simpa using congrArg (fun f : AddMonoidAlgebra ℚ (ℕ × ℕ) ↦ f.coeff (1, 1)) hmem

/-- Active `[Nontrivial]` non-vacuity witness at the pronilpotent level: on the completed graded
algebra of `ℚ[ℕ × ℕ]`, `pronilpotentDerivationAction` sends an element of
`PronilpotentGroup natQuadrantDegrees (tropicalVertexGrade ℚ (ℕ × ℕ) ⊤)` to a non-identity algebra
automorphism. -/
theorem exists_pronilpotentDerivationAction_ne_one :
    ∃ g : PronilpotentGroup natQuadrantDegrees (tropicalVertexGrade ℚ (ℕ × ℕ) ⊤),
      pronilpotentDerivationAction natQuadrantDegrees (tropicalVertexGrade ℚ (ℕ × ℕ) ⊤)
        (AddMonoidAlgebra.grade ℚ : ℕ × ℕ → Submodule ℚ (AddMonoidAlgebra ℚ (ℕ × ℕ)))
        (TropicalVertexLie.toDerivationLieHom ⊤)
        (fun _ _ _ hx _ hb ↦ tropicalVertexLie_toDerivationLieHom_mem_grade ⊤ hx hb) g ≠ 1 := by
  obtain ⟨g₂, hg₂⟩ := tropicalNatQuadrantFirstOrderWallAut_ne_one
  obtain ⟨g, hg⟩ := PronilpotentGroup.projection_surjective natQuadrantDegrees
    (tropicalVertexGrade ℚ (ℕ × ℕ) ⊤) 2 g₂
  refine ⟨g, fun h1 ↦ hg₂ ?_⟩
  ext u
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective u
  let ℬ : ℕ × ℕ → Submodule ℚ (AddMonoidAlgebra ℚ (ℕ × ℕ)) := AddMonoidAlgebra.grade ℚ
  have hproj := congrArg (truncationLimitProjAlgHom natQuadrantDegrees ℬ 2)
    (congrArg (fun φ : ↥(PaperLib.PositiveDegrees.truncationLimitSubalgebra natQuadrantDegrees ℬ)
        ≃ₐ[ℚ] ↥(PaperLib.PositiveDegrees.truncationLimitSubalgebra natQuadrantDegrees ℬ) ↦
      φ (PaperLib.PositiveDegrees.toTruncationLimitAlg natQuadrantDegrees ℬ b)) h1)
  rw [truncationLimitProjAlgHom_pronilpotentDerivationAction_apply, hg, AlgEquiv.one_apply,
    truncationLimitProjAlgHom_toTruncationLimitAlg] at hproj
  simpa only [tropicalNatQuadrantTruncatedAction_def, AlgEquiv.one_apply] using hproj
end TropicalAndWitnesses
end ScatteringDiagram
