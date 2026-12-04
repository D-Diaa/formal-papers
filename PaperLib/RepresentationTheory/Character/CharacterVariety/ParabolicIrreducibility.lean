module

public import PaperLib.GroupTheory.GroupExtension.BorelTorusLevi
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.GroupTheory.TitsSystem.Parabolic.Classification

import TauCeti.GroupTheory.TitsSystem.RankOne

/-!
# Parabolic Subgroups, Sikora Irreducibility, Steinberg Regularity, and Zariski Drilling

Parabolic-subgroup, irreducibility, centralizer-dimension, Steinberg regularity, and topological
drilling foundations for character varieties in groups with a Tits system (`TauCeti.TitsSystem`).

## Main definitions

- `PaperLib.MonoidHom.conjBy`, `PaperLib.Finset.standardMaximalSubsets`: pointwise conjugation on
  `Γ →* G` and singleton-erased maximal subsets of `Fin r`.
- `PaperLib.TitsSystem.borelConj`, `PaperLib.TitsSystem.IsBorel`,
  `PaperLib.TitsSystem.IsParabolic`, `PaperLib.TitsSystem.parabolicOrderIso`,
  `PaperLib.TitsSystem.IsProperParabolic`, `PaperLib.TitsSystem.IsMaximalParabolic`: Borel and
  parabolic subgroups of a Tits system and the conjugate standard parabolic order isomorphism.
- `PaperLib.TitsSystem.IsIrreducibleSubgroup`, `PaperLib.TitsSystem.IsIrreducibleRep`,
  `PaperLib.TitsSystem.IsStronglyIrreducibleRep`,
  `PaperLib.TitsSystem.HasParabolicCentralizers`: Sikora irreducibility, strong irreducibility,
  and the parabolic centralizer condition.
- `PaperLib.Representation.subgroupInvariants`, `PaperLib.Representation.centralizerDim`,
  `PaperLib.Representation.centerDim`, `PaperLib.TitsSystem.IsReductiveAdjointPair`,
  `PaperLib.TitsSystem.IsSteinbergRegular`, `PaperLib.TitsSystem.rankZero`: subgroup invariants,
  centralizer dimensions, reductive adjoint pairs, Steinberg regularity, and the rank-0 Tits
  system.

## Main results

- `PaperLib.MonoidHom.conjBy_eq_self_iff`,
  `PaperLib.MulAction.finiteIndex_stabilizer_iff_finite_orbit`,
  `PaperLib.MulAction.forall_finiteIndex_not_fixes_iff_forall_infinite_orbit`: conjugation
  stabilizer and finite-index vs. finite-orbit equivalences.
- `PaperLib.TitsSystem.IsProperParabolic.exists_isMaximalParabolic_ge`,
  `PaperLib.TitsSystem.ncard_isMaximalParabolic_ge_of_isBorel`: unconditional maximal-parabolic
  domination and exact `Nat.card T.simple` counting.
- `PaperLib.TitsSystem.IsIrreducibleSubgroup.centralizer_eq_center`,
  `PaperLib.TitsSystem.IsIrreducibleRep.conjBy_eq_self_iff`: Sikora's centralizer theorem.
- `PaperLib.TitsSystem.IsSteinbergRegular.centralizerDim_borel_le`,
  `PaperLib.IsIrreducible.exists_mem_forall_notMem_of_subset_closure`,
  `PaperLib.TitsSystem.exists_isIrreducibleSubgroup_sup_zpowers_of_isStronglyIrreducibleRep`,
  `PaperLib.TitsSystem.exists_isIrreducibleSubgroup_sup_zpowers_of_isIrreducibleRep`: Steinberg
  regularity bounds and Zariski-drilling curve selection.

## References

- A. S. Sikora, *Character varieties*, Trans. Amer. Math. Soc. 364 (2012), 5173–5208.
  DOI: `10.1090/s0002-9947-2012-05448-1`.
- R. Steinberg, *Regular elements of semi-simple algebraic groups*, Publ. Math. IHÉS 25 (1965),
  49–80. DOI: `10.1007/bf02684397`.
- J. E. Humphreys, *Linear Algebraic Groups*, Springer, 1975.
  DOI: `10.1007/978-1-4684-9443-3`.
- A. Borel, *Linear Algebraic Groups*, 2nd ed., Springer, 1991.
  DOI: `10.1007/978-1-4612-0941-6`.
- N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Springer, 2002.
  ISBN: `3-540-42650-7`.
-/

public section

namespace PaperLib

namespace MonoidHom
section ConjBy
variable {Γ G : Type*} [Group Γ] [Group G]

/-- Postcomposition of $\rho : \Gamma \to^* G$ with inner conjugation by $g \in G$. -/
def conjBy (g : G) (ρ : Γ →* G) : Γ →* G := (MulAut.conj g).toMonoidHom.comp ρ

/-- Definitional unfolding of `PaperLib.MonoidHom.conjBy`. -/
lemma conjBy_def (g : G) (ρ : Γ →* G) :
    conjBy g ρ = (MulAut.conj g).toMonoidHom.comp ρ := by rfl

/-- Pointwise evaluation of `PaperLib.MonoidHom.conjBy`:
`conjBy g ρ γ = g * ρ γ * g⁻¹`. -/
@[simp, grind =] theorem conjBy_apply (g : G) (ρ : Γ →* G) (γ : Γ) :
    conjBy g ρ γ = g * ρ γ * g⁻¹ := by rfl

/-- Conjugating $\rho : \Gamma \to^* G$ by $1 \in G$ acts as the identity. -/
@[simp] theorem conjBy_one (ρ : Γ →* G) : conjBy 1 ρ = ρ := by ext γ; simp

/-- Conjugating $\rho$ by $g h$ equals conjugating `conjBy h ρ` by $g$. -/
theorem conjBy_mul (g h : G) (ρ : Γ →* G) : conjBy (g * h) ρ = conjBy g (conjBy h ρ) := by
  ext γ; simp [mul_assoc]

/-- The image subgroup of `conjBy g ρ` is the `MulAut.conj g`-image of `ρ.range`. -/
theorem range_conjBy (g : G) (ρ : Γ →* G) :
    (conjBy g ρ).range = ρ.range.map (MulAut.conj g).toMonoidHom :=
  _root_.MonoidHom.range_comp (MulAut.conj g).toMonoidHom ρ

/-- $g \in G$ fixes $\rho : \Gamma \to^* G$ under `conjBy` iff $g$ centralizes $\rho(\Gamma)$. -/
theorem conjBy_eq_self_iff {g : G} {ρ : Γ →* G} :
    conjBy g ρ = ρ ↔ g ∈ Subgroup.centralizer (ρ.range : Set G) := by
  rw [DFunLike.ext_iff, Subgroup.mem_centralizer_iff]
  refine ⟨fun h x hx ↦ ?_, fun h γ ↦ mul_inv_eq_iff_eq_mul.mpr (h (ρ γ) ⟨γ, rfl⟩).symm⟩
  obtain ⟨γ, rfl⟩ := hx; exact (mul_inv_eq_iff_eq_mul.mp (h γ)).symm

end ConjBy
end MonoidHom

namespace MulAction
section OrbitFiniteIndex
variable {Γ X : Type*} [Group Γ] [_root_.MulAction Γ X]

/-- The stabilizer $\Gamma_x$ has finite index in $\Gamma$ iff $\Gamma \cdot x$ is finite. -/
theorem finiteIndex_stabilizer_iff_finite_orbit (x : X) :
    (_root_.MulAction.stabilizer Γ x).FiniteIndex ↔ (_root_.MulAction.orbit Γ x).Finite := by
  rw [Subgroup.finiteIndex_iff_finite_quotient, ← Set.finite_coe_iff]
  exact (_root_.MulAction.orbitEquivQuotientStabilizer Γ x).finite_iff.symm

/-- No finite-index $\Delta \le \Gamma$ fixes $x$ with $P(x)$ iff every such $x$ has infinite
orbit. -/
theorem forall_finiteIndex_not_fixes_iff_forall_infinite_orbit (P : X → Prop) :
    (∀ ⦃Δ : Subgroup Γ⦄, Δ.FiniteIndex → ∀ x : X, P x → ¬ ∀ γ ∈ Δ, γ • x = x) ↔
      ∀ x : X, P x → ¬ (_root_.MulAction.orbit Γ x).Finite :=
  ⟨fun h x hx horb ↦ h ((finiteIndex_stabilizer_iff_finite_orbit x).mpr horb) x hx
      fun _ hγ ↦ _root_.MulAction.mem_stabilizer_iff.mp hγ,
    fun h _ _ x hx hfix ↦ h x hx <| (finiteIndex_stabilizer_iff_finite_orbit x).mp <|
      Subgroup.finiteIndex_of_le fun γ hγ ↦ _root_.MulAction.mem_stabilizer_iff.mpr (hfix γ hγ)⟩

end OrbitFiniteIndex
end MulAction

namespace Finset

/-- Maximal proper subsets of `Fin r` obtained via `Finset.erase`. -/
def standardMaximalSubsets (r : ℕ) : _root_.Finset (_root_.Finset (Fin r)) :=
  _root_.Finset.univ.image fun i : Fin r ↦ _root_.Finset.univ.erase i

/-- Definitional unfolding of `PaperLib.Finset.standardMaximalSubsets`. -/
lemma standardMaximalSubsets_def (r : ℕ) :
    standardMaximalSubsets r =
      _root_.Finset.univ.image fun i : Fin r ↦ _root_.Finset.univ.erase i := by rfl

/-- Membership characterization for `PaperLib.Finset.standardMaximalSubsets r`. -/
@[grind =] theorem mem_standardMaximalSubsets_iff {r : ℕ} {S : _root_.Finset (Fin r)} :
    S ∈ standardMaximalSubsets r ↔ ∃ i : Fin r, _root_.Finset.univ.erase i = S := by
  simp [standardMaximalSubsets_def]

/-- There are $r$ standard maximal subsets of `Fin r`. -/
@[simp] theorem card_standardMaximalSubsets (r : ℕ) : (standardMaximalSubsets r).card = r := by
  rw [standardMaximalSubsets_def, _root_.Finset.card_image_of_injective, _root_.Finset.card_fin]
  intro i j hij; dsimp only at hij; by_contra hne
  exact _root_.Finset.notMem_erase i _root_.Finset.univ
    (hij ▸ _root_.Finset.mem_erase.mpr ⟨hne, _root_.Finset.mem_univ i⟩)

end Finset

namespace TitsSystem

section ParabolicSubgroups
variable {G : Type*} [Group G]

/-- The conjugate Borel subgroup $g B g^{-1}$ of a Tits system $T$ by $g \in G$. -/
def borelConj (T : TauCeti.TitsSystem G) (g : G) : Subgroup G :=
  T.subgroupB.map (MulAut.conj g).toMonoidHom

/-- Definitional unfolding of `PaperLib.TitsSystem.borelConj`. -/
lemma borelConj_def (T : TauCeti.TitsSystem G) (g : G) :
    borelConj T g = T.subgroupB.map (MulAut.conj g).toMonoidHom := by rfl

/-- Membership characterization for `borelConj T g`: $x \in g B g^{-1} \iff g^{-1} x g \in B$. -/
@[simp, grind =] theorem mem_borelConj_iff {T : TauCeti.TitsSystem G} {g x : G} :
    x ∈ borelConj T g ↔ g⁻¹ * x * g ∈ T.subgroupB := by
  rw [borelConj_def, Subgroup.mem_map]
  exact ⟨fun ⟨b, hb, hbx⟩ ↦ by simpa [hbx.symm, mul_assoc] using hb,
    fun hx ↦ ⟨g⁻¹ * x * g, hx, by simp [mul_assoc]⟩⟩

/-- Conjugating `T.subgroupB` by $1 \in G$ recovers `T.subgroupB`. -/
@[simp] theorem borelConj_one (T : TauCeti.TitsSystem G) : borelConj T 1 = T.subgroupB := by
  ext x; simp

/-- Conjugating `T.subgroupB` by $g h$ equals conjugating `borelConj T h` by $g$. -/
theorem borelConj_mul (T : TauCeti.TitsSystem G) (g h : G) :
    borelConj T (g * h) = (borelConj T h).map (MulAut.conj g).toMonoidHom := by
  rw [borelConj_def, borelConj_def, Subgroup.map_map]; congr 1; ext b; simp [mul_assoc]

/-- A subgroup $B' \le G$ is a *Borel subgroup* of $T$ if it is conjugate to `T.subgroupB`. -/
def IsBorel (T : TauCeti.TitsSystem G) (B' : Subgroup G) : Prop := ∃ g : G, B' = borelConj T g

/-- Definitional unfolding of `PaperLib.TitsSystem.IsBorel`. -/
lemma isBorel_def (T : TauCeti.TitsSystem G) (B' : Subgroup G) :
    IsBorel T B' ↔ ∃ g : G, B' = borelConj T g := Iff.rfl

/-- Characterization of `PaperLib.TitsSystem.IsBorel` as conjugacy to `T.subgroupB`. -/
@[grind =] theorem isBorel_iff {T : TauCeti.TitsSystem G} {B' : Subgroup G} :
    IsBorel T B' ↔ ∃ g : G, B' = borelConj T g := Iff.rfl

/-- The distinguished subgroup `T.subgroupB` is a Borel subgroup of $T$. -/
theorem isBorel_subgroupB (T : TauCeti.TitsSystem G) : IsBorel T T.subgroupB :=
  ⟨1, (borelConj_one T).symm⟩

/-- Every conjugate `borelConj T g` is a Borel subgroup of $T$. -/
theorem isBorel_borelConj (T : TauCeti.TitsSystem G) (g : G) : IsBorel T (borelConj T g) :=
  ⟨g, rfl⟩

/-- Borel subgroups of $T$ are closed under inner conjugation. -/
theorem IsBorel.map_conj {T : TauCeti.TitsSystem G} {B' : Subgroup G} (hB : IsBorel T B') (g : G) :
    IsBorel T (B'.map (MulAut.conj g).toMonoidHom) :=
  let ⟨h, hh⟩ := hB; ⟨g * h, hh ▸ (borelConj_mul T g h).symm⟩

/-- A subgroup $P \le G$ is a *parabolic subgroup* of $T$ if it contains a Borel subgroup of $T$. -/
def IsParabolic (T : TauCeti.TitsSystem G) (P : Subgroup G) : Prop :=
  ∃ B', IsBorel T B' ∧ B' ≤ P

/-- Definitional unfolding of `PaperLib.TitsSystem.IsParabolic`. -/
lemma isParabolic_def (T : TauCeti.TitsSystem G) (P : Subgroup G) :
    IsParabolic T P ↔ ∃ B', IsBorel T B' ∧ B' ≤ P := Iff.rfl

/-- Characterization of `PaperLib.TitsSystem.IsParabolic` as containing a Borel subgroup of $T$. -/
@[grind =] theorem isParabolic_iff {T : TauCeti.TitsSystem G} {P : Subgroup G} :
    IsParabolic T P ↔ ∃ B', IsBorel T B' ∧ B' ≤ P := Iff.rfl

/-- Every Borel subgroup of $T$ is parabolic. -/
theorem IsBorel.isParabolic {T : TauCeti.TitsSystem G} {B' : Subgroup G} (hB : IsBorel T B') :
    IsParabolic T B' := ⟨B', hB, le_rfl⟩

/-- The ambient group $\top \le G$ is parabolic. -/
theorem isParabolic_top (T : TauCeti.TitsSystem G) : IsParabolic T ⊤ :=
  ⟨T.subgroupB, isBorel_subgroupB T, le_top⟩

/-- Every standard parabolic subgroup `T.standardParabolic J` is parabolic. -/
theorem isParabolic_standardParabolic (T : TauCeti.TitsSystem G) (J : Set T.simple) :
    IsParabolic T (T.standardParabolic J) :=
  ⟨T.subgroupB, isBorel_subgroupB T, T.subgroupB_le_standardParabolic J⟩

/-- Overgroups of parabolic subgroups of $T$ are parabolic. -/
theorem IsParabolic.of_le {T : TauCeti.TitsSystem G} {P Q : Subgroup G} (hP : IsParabolic T P)
    (hPQ : P ≤ Q) : IsParabolic T Q :=
  let ⟨B', hB', hBP⟩ := hP; ⟨B', hB', hBP.trans hPQ⟩

/-- Parabolic subgroups of $T$ are closed under inner conjugation. -/
theorem IsParabolic.map_conj {T : TauCeti.TitsSystem G} {P : Subgroup G} (hP : IsParabolic T P)
    (g : G) : IsParabolic T (P.map (MulAut.conj g).toMonoidHom) :=
  let ⟨B', hB', hBP⟩ := hP
  ⟨B'.map (MulAut.conj g).toMonoidHom, hB'.map_conj g, Subgroup.map_mono hBP⟩

private lemma map_conj_inv_map_conj (P : Subgroup G) (g : G) :
    (P.map (MulAut.conj g).toMonoidHom).map (MulAut.conj g⁻¹).toMonoidHom = P := by
  rw [Subgroup.map_map]; convert Subgroup.map_id P; ext x; simp [mul_assoc]

private lemma map_conj_map_conj_inv (P : Subgroup G) (g : G) :
    (P.map (MulAut.conj g⁻¹).toMonoidHom).map (MulAut.conj g).toMonoidHom = P := by
  simpa using map_conj_inv_map_conj P g⁻¹

/-- Order isomorphism between `Set T.simple` and subgroups containing `borelConj T g`. -/
noncomputable def parabolicOrderIso (T : TauCeti.TitsSystem G) (g : G) :
    Set T.simple ≃o Set.Ici (borelConj T g) where
  toFun J := ⟨(T.standardParabolic J).map (MulAut.conj g).toMonoidHom,
    Subgroup.map_mono (T.subgroupB_le_standardParabolic J)⟩
  invFun Q := T.standardParabolicOrderIso.symm ⟨Q.val.map (MulAut.conj g⁻¹).toMonoidHom, by
    intro b hb; exact ⟨g * b * g⁻¹, Q.property ⟨b, hb, rfl⟩, by simp [mul_assoc]⟩⟩
  left_inv J := by
    dsimp only; conv_rhs => rw [← T.standardParabolicOrderIso.symm_apply_apply J]
    congr 1; apply Subtype.ext; dsimp only
    exact (map_conj_inv_map_conj (T.standardParabolic J) g).trans
      (T.standardParabolicOrderIso_apply J).symm
  right_inv Q := by
    apply Subtype.ext; dsimp only
    rw [← T.standardParabolicOrderIso_apply, T.standardParabolicOrderIso.apply_symm_apply]
    exact map_conj_map_conj_inv Q.val g
  map_rel_iff' {J₁ J₂} := by
    change (T.standardParabolic J₁).map (MulAut.conj g).toMonoidHom ≤
      (T.standardParabolic J₂).map (MulAut.conj g).toMonoidHom ↔ J₁ ≤ J₂
    rw [Subgroup.map_le_map_iff_of_injective (MulAut.conj g).injective,
      T.standardParabolic_le_standardParabolic_iff]

/-- Evaluation formula for `parabolicOrderIso T g` on a subset $J \subseteq S$. -/
@[simp] theorem parabolicOrderIso_apply (T : TauCeti.TitsSystem G) (g : G) (J : Set T.simple) :
    (parabolicOrderIso T g J).val =
      (T.standardParabolic J).map (MulAut.conj g).toMonoidHom := by rfl

/-- Membership characterization for the inverse of `parabolicOrderIso T g` via Bruhat cells. -/
@[simp] theorem mem_parabolicOrderIso_symm_apply (T : TauCeti.TitsSystem G) (g : G)
    (P : Set.Ici (borelConj T g)) (s : T.simple) :
    s ∈ (parabolicOrderIso T g).symm P ↔
      T.bruhatCell (s : T.WeylGroup) ⊆ P.val.map (MulAut.conj g⁻¹).toMonoidHom :=
  T.mem_standardParabolicOrderIso_symm_apply _ s

/-- Every parabolic subgroup of $T$ is conjugate to a standard parabolic subgroup `P_J`. -/
theorem isParabolic_iff_exists_standardParabolic {T : TauCeti.TitsSystem G} {P : Subgroup G} :
    IsParabolic T P ↔
      ∃ (g : G) (J : Set T.simple),
        P = (T.standardParabolic J).map (MulAut.conj g).toMonoidHom := by
  refine ⟨fun ⟨_, ⟨g, rfl⟩, hBP⟩ ↦ ⟨g, (parabolicOrderIso T g).symm ⟨P, hBP⟩, ?_⟩,
    fun ⟨g, J, hP⟩ ↦ hP ▸ (isParabolic_standardParabolic T J).map_conj g⟩
  exact congrArg Subtype.val ((parabolicOrderIso T g).apply_symm_apply ⟨P, hBP⟩).symm

/-- A subgroup $P \le G$ is a *proper parabolic* of $T$ if $P$ is parabolic and $P \ne \top$. -/
def IsProperParabolic (T : TauCeti.TitsSystem G) (P : Subgroup G) : Prop :=
  IsParabolic T P ∧ P ≠ ⊤

/-- Characterization of `PaperLib.TitsSystem.IsProperParabolic` as parabolic and distinct from
$\top$. -/
@[grind =] theorem isProperParabolic_iff {T : TauCeti.TitsSystem G} {P : Subgroup G} :
    IsProperParabolic T P ↔ IsParabolic T P ∧ P ≠ ⊤ := Iff.rfl

/-- Every proper parabolic subgroup is parabolic. -/
theorem IsProperParabolic.isParabolic {T : TauCeti.TitsSystem G} {P : Subgroup G}
    (hP : IsProperParabolic T P) : IsParabolic T P := hP.1

/-- Every proper parabolic subgroup is distinct from $\top$. -/
theorem IsProperParabolic.ne_top {T : TauCeti.TitsSystem G} {P : Subgroup G}
    (hP : IsProperParabolic T P) : P ≠ ⊤ := hP.2

/-- A standard parabolic subgroup `T.standardParabolic J` equals $\top$ iff $J = \mathrm{univ}$. -/
@[simp] theorem standardParabolic_eq_top_iff {T : TauCeti.TitsSystem G} {J : Set T.simple} :
    T.standardParabolic J = ⊤ ↔ J = Set.univ :=
  ⟨fun h ↦ T.standardParabolicOrderIso.injective (Subtype.ext (by simpa using h)),
    fun h ↦ by simp [h]⟩

/-- A standard parabolic `T.standardParabolic J` is proper iff $J \ne \mathrm{univ}$. -/
theorem isProperParabolic_standardParabolic_iff {T : TauCeti.TitsSystem G} {J : Set T.simple} :
    IsProperParabolic T (T.standardParabolic J) ↔ J ≠ Set.univ := by
  rw [IsProperParabolic, Ne, standardParabolic_eq_top_iff,
    and_iff_right (isParabolic_standardParabolic T J)]

/-- Proper parabolic subgroups of $T$ are closed under inner conjugation. -/
theorem IsProperParabolic.map_conj {T : TauCeti.TitsSystem G} {P : Subgroup G}
    (hP : IsProperParabolic T P) (g : G) :
    IsProperParabolic T (P.map (MulAut.conj g).toMonoidHom) := by
  refine ⟨hP.1.map_conj g, fun htop ↦ hP.2 ?_⟩
  rw [← map_conj_inv_map_conj P g, htop]
  exact Subgroup.map_top_of_surjective _ (MulAut.conj g⁻¹).surjective

/-- $M \le G$ is a *maximal parabolic* of $T$ if $M$ is parabolic and a coatom in `Subgroup G`. -/
def IsMaximalParabolic (T : TauCeti.TitsSystem G) (M : Subgroup G) : Prop :=
  IsParabolic T M ∧ IsCoatom M

/-- Characterization of `PaperLib.TitsSystem.IsMaximalParabolic` as a parabolic coatom. -/
@[grind =] theorem isMaximalParabolic_iff {T : TauCeti.TitsSystem G} {M : Subgroup G} :
    IsMaximalParabolic T M ↔ IsParabolic T M ∧ IsCoatom M := Iff.rfl

/-- Every maximal parabolic subgroup is parabolic. -/
theorem IsMaximalParabolic.isParabolic {T : TauCeti.TitsSystem G} {M : Subgroup G}
    (hM : IsMaximalParabolic T M) : IsParabolic T M := hM.1

/-- Every maximal parabolic subgroup is distinct from $\top$. -/
theorem IsMaximalParabolic.ne_top {T : TauCeti.TitsSystem G} {M : Subgroup G}
    (hM : IsMaximalParabolic T M) : M ≠ ⊤ := hM.2.1

/-- Every maximal parabolic subgroup is a proper parabolic subgroup. -/
theorem IsMaximalParabolic.isProperParabolic {T : TauCeti.TitsSystem G} {M : Subgroup G}
    (hM : IsMaximalParabolic T M) : IsProperParabolic T M := ⟨hM.1, hM.ne_top⟩

/-- Maximal parabolics above `borelConj T g` are $g$-conjugates of `T.standardParabolic {s}ᶜ`. -/
theorem isMaximalParabolic_and_borelConj_le_iff {T : TauCeti.TitsSystem G} {g : G}
    {M : Subgroup G} :
    IsMaximalParabolic T M ∧ borelConj T g ≤ M ↔
      ∃ s : T.simple, M = (T.standardParabolic {s}ᶜ).map (MulAut.conj g).toMonoidHom := by
  constructor
  · rintro ⟨⟨_, hco⟩, hBM⟩
    obtain ⟨s, hs⟩ := (Set.isCoatom_iff _).mp
      (((parabolicOrderIso T g).symm.isCoatom_iff ⟨M, hBM⟩).mpr (hco.Ici hBM))
    have happ := congrArg (parabolicOrderIso T g) hs
    rw [(parabolicOrderIso T g).apply_symm_apply] at happ
    exact ⟨s, congrArg Subtype.val happ⟩
  · rintro ⟨s, rfl⟩
    let P : Set.Ici (borelConj T g) := parabolicOrderIso T g {s}ᶜ
    have hco_P : IsCoatom P :=
      ((parabolicOrderIso T g).isCoatom_iff {s}ᶜ).mpr (Set.isCoatom_singleton_compl s)
    exact ⟨⟨⟨borelConj T g, isBorel_borelConj T g, P.property⟩,
      IsCoatom.of_isCoatom_coe_Ici hco_P⟩, P.property⟩

/-- Unconditionally, every proper parabolic subgroup of $T$ lies in a maximal parabolic of $T$. -/
theorem IsProperParabolic.exists_isMaximalParabolic_ge {T : TauCeti.TitsSystem G} {P : Subgroup G}
    (hP : IsProperParabolic T P) : ∃ M, IsMaximalParabolic T M ∧ P ≤ M := by
  obtain ⟨g, J, rfl⟩ := isParabolic_iff_exists_standardParabolic.mp hP.1
  have hJ : ∃ s : T.simple, s ∉ J := by
    by_contra! hall; apply hP.ne_top; rw [Set.eq_univ_of_forall hall, T.standardParabolic_univ]
    exact Subgroup.map_top_of_surjective _ (MulAut.conj g).surjective
  obtain ⟨s, hs⟩ := hJ
  exact ⟨(T.standardParabolic {s}ᶜ).map (MulAut.conj g).toMonoidHom,
    (isMaximalParabolic_and_borelConj_le_iff.mpr ⟨s, rfl⟩).1,
    Subgroup.map_mono (T.standardParabolic_monotone fun x hx hxs ↦ hs (hxs ▸ hx))⟩

private noncomputable def maximalParabolicAt (T : TauCeti.TitsSystem G) (g : G) (s : T.simple) :
    Subgroup G := (T.standardParabolic {s}ᶜ).map (MulAut.conj g).toMonoidHom

private lemma maximalParabolicAt_injective (T : TauCeti.TitsSystem G) (g : G) :
    Function.Injective (maximalParabolicAt T g) := fun _ _ h ↦
  Set.singleton_eq_singleton_iff.mp <| compl_inj_iff.mp <|
    (parabolicOrderIso T g).injective (Subtype.ext h)

private lemma setOf_isMaximalParabolic_and_borelConj_le (T : TauCeti.TitsSystem G) (g : G) :
    {M : Subgroup G | IsMaximalParabolic T M ∧ borelConj T g ≤ M} =
      Set.range (maximalParabolicAt T g) := by
  ext M; simp only [Set.mem_ofPred_eq, isMaximalParabolic_and_borelConj_le_iff, Set.mem_range,
    maximalParabolicAt, eq_comm]

/-- When `T.simple` is finite, each Borel subgroup lies in finitely many maximal parabolics. -/
theorem finite_isMaximalParabolic_ge_of_isBorel {T : TauCeti.TitsSystem G} [Finite T.simple]
    {B' : Subgroup G} (hB : IsBorel T B') :
    {M : Subgroup G | IsMaximalParabolic T M ∧ B' ≤ M}.Finite := by
  obtain ⟨g, rfl⟩ := hB
  exact setOf_isMaximalParabolic_and_borelConj_le T g ▸ Set.finite_range (maximalParabolicAt T g)

/-- When `T.simple` is finite, each Borel lies in `Nat.card T.simple` maximal parabolics. -/
theorem ncard_isMaximalParabolic_ge_of_isBorel {T : TauCeti.TitsSystem G} [Finite T.simple]
    {B' : Subgroup G} (hB : IsBorel T B') :
    {M : Subgroup G | IsMaximalParabolic T M ∧ B' ≤ M}.ncard = Nat.card T.simple := by
  obtain ⟨g, rfl⟩ := hB
  classical
  cases nonempty_fintype T.simple
  rw [setOf_isMaximalParabolic_and_borelConj_le T g, ← Set.image_univ, ← _root_.Finset.coe_univ,
    ← _root_.Finset.coe_image, Set.ncard_coe_finset,
    _root_.Finset.card_image_of_injective _ (maximalParabolicAt_injective T g),
    _root_.Finset.card_univ, Nat.card_eq_fintype_card]

/-- In a rank-$\le 1$ Tits system (`Subsingleton T.simple`), every maximal parabolic subgroup is a
Borel subgroup. -/
theorem IsMaximalParabolic.isBorel_of_subsingleton_simple {T : TauCeti.TitsSystem G}
    [Subsingleton T.simple] {M : Subgroup G} (hM : IsMaximalParabolic T M) : IsBorel T M := by
  obtain ⟨_, ⟨g, rfl⟩, hBM⟩ := hM.1
  obtain ⟨s, rfl⟩ := isMaximalParabolic_and_borelConj_le_iff.mp ⟨hM, hBM⟩
  have hcompl : ({s}ᶜ : Set T.simple) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦ ht (Subsingleton.elim t s)
  rw [hcompl, T.standardParabolic_empty, ← borelConj_def]; exact isBorel_borelConj T g

end ParabolicSubgroups

section SikoraIrreducibility
variable {G : Type*} [Group G]

/-- A subgroup $H \le G$ is *irreducible* in $T$ if no proper parabolic of $T$ contains $H$. -/
def IsIrreducibleSubgroup (T : TauCeti.TitsSystem G) (H : Subgroup G) : Prop :=
  ∀ ⦃P : Subgroup G⦄, IsProperParabolic T P → ¬ H ≤ P

/-- Characterization of `PaperLib.TitsSystem.IsIrreducibleSubgroup`. -/
@[grind =] theorem isIrreducibleSubgroup_iff {T : TauCeti.TitsSystem G} {H : Subgroup G} :
    IsIrreducibleSubgroup T H ↔ ∀ ⦃P : Subgroup G⦄, IsProperParabolic T P → ¬ H ≤ P := Iff.rfl

/-- A homomorphism $\rho : \Gamma \to^* G$ is *irreducible* if $\rho(\Gamma)$ is irreducible. -/
def IsIrreducibleRep (T : TauCeti.TitsSystem G) {Γ : Type*} [Group Γ] (ρ : Γ →* G) : Prop :=
  IsIrreducibleSubgroup T ρ.range

/-- Characterization of `PaperLib.TitsSystem.IsIrreducibleRep` via irreducibility of
`ρ.range`. -/
@[simp, grind =] theorem isIrreducibleRep_iff {T : TauCeti.TitsSystem G} {Γ : Type*} [Group Γ]
    {ρ : Γ →* G} : IsIrreducibleRep T ρ ↔ IsIrreducibleSubgroup T ρ.range := Iff.rfl

/-- $\rho : \Gamma \to^* G$ is *strongly irreducible* if every finite-index $\Delta \le \Gamma$ has
irreducible image $\rho(\Delta)$. -/
def IsStronglyIrreducibleRep (T : TauCeti.TitsSystem G) {Γ : Type*} [Group Γ] (ρ : Γ →* G) : Prop :=
  ∀ ⦃Δ : Subgroup Γ⦄, Δ.FiniteIndex → IsIrreducibleSubgroup T (Δ.map ρ)

/-- Characterization of `PaperLib.TitsSystem.IsStronglyIrreducibleRep` on finite-index
subgroups. -/
@[grind =] theorem isStronglyIrreducibleRep_iff {T : TauCeti.TitsSystem G} {Γ : Type*} [Group Γ]
    {ρ : Γ →* G} : IsStronglyIrreducibleRep T ρ ↔
      ∀ ⦃Δ : Subgroup Γ⦄, Δ.FiniteIndex → IsIrreducibleSubgroup T (Δ.map ρ) := Iff.rfl

/-- Any overgroup of an irreducible subgroup is irreducible. -/
theorem IsIrreducibleSubgroup.mono {T : TauCeti.TitsSystem G} {H₁ H₂ : Subgroup G}
    (h₁ : IsIrreducibleSubgroup T H₁) (h : H₁ ≤ H₂) : IsIrreducibleSubgroup T H₂ :=
  fun _ hP h₂ ↦ h₁ hP (h.trans h₂)

/-- The ambient subgroup $\top \le G$ is irreducible with respect to any Tits system $T$. -/
theorem isIrreducibleSubgroup_top (T : TauCeti.TitsSystem G) : IsIrreducibleSubgroup T ⊤ :=
  fun _ hP htop ↦ hP.ne_top (top_le_iff.mp htop)

/-- $H \le G$ is irreducible iff $H$ lies in no maximal parabolic subgroup of $T$. -/
theorem isIrreducibleSubgroup_iff_forall_isMaximalParabolic {T : TauCeti.TitsSystem G}
    {H : Subgroup G} :
    IsIrreducibleSubgroup T H ↔ ∀ ⦃M : Subgroup G⦄, IsMaximalParabolic T M → ¬ H ≤ M :=
  ⟨fun hH _ hM ↦ hH hM.isProperParabolic,
    fun hH _ hP hHP ↦ let ⟨_, hM, hPM⟩ := hP.exists_isMaximalParabolic_ge; hH hM (hHP.trans hPM)⟩

/-- $\rho : \Gamma \to^* G$ is irreducible iff $\rho(\Gamma)$ lies in no maximal parabolic. -/
theorem isIrreducibleRep_iff_forall_isMaximalParabolic {T : TauCeti.TitsSystem G} {Γ : Type*}
    [Group Γ] {ρ : Γ →* G} :
    IsIrreducibleRep T ρ ↔ ∀ ⦃M : Subgroup G⦄, IsMaximalParabolic T M → ¬ ρ.range ≤ M :=
  isIrreducibleSubgroup_iff_forall_isMaximalParabolic

/-- Every strongly irreducible homomorphism $\rho : \Gamma \to^* G$ is irreducible. -/
theorem IsStronglyIrreducibleRep.isIrreducibleRep {T : TauCeti.TitsSystem G} {Γ : Type*} [Group Γ]
    {ρ : Γ →* G} (hρ : IsStronglyIrreducibleRep T ρ) : IsIrreducibleRep T ρ := by
  rw [IsIrreducibleRep, ← Subgroup.map_top ρ]; exact hρ inferInstance

/-- Strong irreducibility holds iff no finite-index image lies in a maximal parabolic. -/
theorem isStronglyIrreducibleRep_iff_forall_isMaximalParabolic {T : TauCeti.TitsSystem G}
    {Γ : Type*} [Group Γ] {ρ : Γ →* G} :
    IsStronglyIrreducibleRep T ρ ↔
      ∀ ⦃Δ : Subgroup Γ⦄, Δ.FiniteIndex →
        ∀ ⦃M : Subgroup G⦄, IsMaximalParabolic T M → ¬ Δ.map ρ ≤ M :=
  forall₂_congr fun _ _ ↦ isIrreducibleSubgroup_iff_forall_isMaximalParabolic

/-- Irreducible subgroups of $T$ are preserved under inner conjugation. -/
theorem IsIrreducibleSubgroup.map_conj {T : TauCeti.TitsSystem G} {H : Subgroup G}
    (hH : IsIrreducibleSubgroup T H) (g : G) :
    IsIrreducibleSubgroup T (H.map (MulAut.conj g).toMonoidHom) := fun _ hP hle ↦
  hH (hP.map_conj g⁻¹) (map_conj_inv_map_conj H g ▸ Subgroup.map_mono hle)

/-- Subgroup irreducibility in $T$ is invariant under inner conjugation. -/
theorem isIrreducibleSubgroup_map_conj_iff {T : TauCeti.TitsSystem G} {H : Subgroup G} (g : G) :
    IsIrreducibleSubgroup T (H.map (MulAut.conj g).toMonoidHom) ↔ IsIrreducibleSubgroup T H :=
  ⟨fun h ↦ map_conj_inv_map_conj H g ▸ h.map_conj g⁻¹, fun h ↦ h.map_conj g⟩

/-- Representation irreducibility is invariant under `PaperLib.MonoidHom.conjBy`. -/
theorem isIrreducibleRep_conjBy_iff {T : TauCeti.TitsSystem G} {Γ : Type*} [Group Γ] (g : G)
    (ρ : Γ →* G) : IsIrreducibleRep T (MonoidHom.conjBy g ρ) ↔ IsIrreducibleRep T ρ := by
  rw [IsIrreducibleRep, IsIrreducibleRep, MonoidHom.range_conjBy,
    isIrreducibleSubgroup_map_conj_iff g]

/-- Strong irreducibility is invariant under `PaperLib.MonoidHom.conjBy`. -/
theorem isStronglyIrreducibleRep_conjBy_iff {T : TauCeti.TitsSystem G} {Γ : Type*} [Group Γ]
    (g : G) (ρ : Γ →* G) :
    IsStronglyIrreducibleRep T (MonoidHom.conjBy g ρ) ↔ IsStronglyIrreducibleRep T ρ :=
  forall₂_congr fun _ _ ↦ by
    rw [MonoidHom.conjBy_def, ← Subgroup.map_map, isIrreducibleSubgroup_map_conj_iff g]

/-- Precomposing with a surjective homomorphism preserves and reflects irreducibility. -/
theorem isIrreducibleRep_comp_iff_of_surjective {T : TauCeti.TitsSystem G} {Γ Γ' : Type*}
    [Group Γ] [Group Γ'] {ρ : Γ →* G} {q : Γ' →* Γ} (hq : Function.Surjective q) :
    IsIrreducibleRep T (ρ.comp q) ↔ IsIrreducibleRep T ρ := by
  rw [IsIrreducibleRep, IsIrreducibleRep, _root_.MonoidHom.range_comp,
    _root_.MonoidHom.range_eq_top.mpr hq, Subgroup.map_top]

/-- Precomposing with a surjective homomorphism preserves and reflects strong irreducibility. -/
theorem isStronglyIrreducibleRep_comp_iff_of_surjective {T : TauCeti.TitsSystem G} {Γ Γ' : Type*}
    [Group Γ] [Group Γ'] {ρ : Γ →* G} {q : Γ' →* Γ} (hq : Function.Surjective q) :
    IsStronglyIrreducibleRep T (ρ.comp q) ↔ IsStronglyIrreducibleRep T ρ := by
  refine ⟨fun hcomp Δ hΔ ↦ ?_, fun hρ Δ' hΔ' ↦ ?_⟩
  · have hmap : (Δ.comap q).map (ρ.comp q) = Δ.map ρ := by
      rw [← Subgroup.map_map, Subgroup.map_comap_eq_self_of_surjective hq]
    exact hmap ▸ hcomp (Δ := Δ.comap q) inferInstance
  · have hmap : Δ'.map (ρ.comp q) = (Δ'.map q).map ρ := (Subgroup.map_map _ _ _).symm
    exact hmap ▸ hρ (Subgroup.FiniteIndex.map_of_surjective Δ' hq)

/-- Mixin asserting that every $g \notin Z(G)$ has $Z_G(\{g\})$ inside a proper parabolic of $T$. -/
class HasParabolicCentralizers (T : TauCeti.TitsSystem G) : Prop where
  /-- Every non-central element has its centralizer contained in a proper parabolic of $T$. -/
  exists_isProperParabolic_centralizer_le :
    ∀ ⦃g : G⦄, g ∉ Subgroup.center G →
      ∃ P, IsProperParabolic T P ∧ Subgroup.centralizer ({g} : Set G) ≤ P

/-- Characterization of `PaperLib.TitsSystem.HasParabolicCentralizers`. -/
@[grind =] theorem hasParabolicCentralizers_iff (T : TauCeti.TitsSystem G) :
    HasParabolicCentralizers T ↔
      ∀ ⦃g : G⦄, g ∉ Subgroup.center G →
        ∃ P, IsProperParabolic T P ∧ Subgroup.centralizer ({g} : Set G) ≤ P :=
  ⟨fun h ↦ h.exists_isProperParabolic_centralizer_le, fun h ↦ ⟨h⟩⟩

/-- **Sikora's centralizer theorem**: under `HasParabolicCentralizers`, irreducible $H \le G$
satisfies $Z_G(H) = Z(G)$. -/
theorem IsIrreducibleSubgroup.centralizer_eq_center {T : TauCeti.TitsSystem G}
    [HasParabolicCentralizers T] {H : Subgroup G} (hH : IsIrreducibleSubgroup T H) :
    Subgroup.centralizer (H : Set G) = Subgroup.center G := by
  refine le_antisymm (fun g hg ↦ ?_) (Subgroup.center_le_centralizer (H : Set G))
  by_contra hgnc
  obtain ⟨P, hP, hZP⟩ :=
    HasParabolicCentralizers.exists_isProperParabolic_centralizer_le (T := T) hgnc
  exact hH hP fun h hh ↦ hZP <| Subgroup.mem_centralizer_iff.mpr fun _ hx ↦
    Set.mem_singleton_iff.mp hx ▸ (Subgroup.mem_centralizer_iff.mp hg h hh).symm

/-- **Sikora's centralizer theorem** for representations: $Z_G(\rho(\Gamma)) = Z(G)$. -/
theorem IsIrreducibleRep.centralizer_range_eq_center {T : TauCeti.TitsSystem G}
    [HasParabolicCentralizers T] {Γ : Type*} [Group Γ] {ρ : Γ →* G} (hρ : IsIrreducibleRep T ρ) :
    Subgroup.centralizer (ρ.range : Set G) = Subgroup.center G :=
  IsIrreducibleSubgroup.centralizer_eq_center (T := T) hρ

/-- Under `HasParabolicCentralizers`, `conjBy g ρ = ρ` iff $g \in Z(G)$ for irreducible $\rho$. -/
theorem IsIrreducibleRep.conjBy_eq_self_iff {T : TauCeti.TitsSystem G} [HasParabolicCentralizers T]
    {Γ : Type*} [Group Γ] {ρ : Γ →* G} (hρ : IsIrreducibleRep T ρ) (g : G) :
    MonoidHom.conjBy g ρ = ρ ↔ g ∈ Subgroup.center G := by
  rw [MonoidHom.conjBy_eq_self_iff, IsIrreducibleRep.centralizer_range_eq_center (T := T) hρ]

end SikoraIrreducibility
end TitsSystem

namespace Representation
section SubgroupInvariants
variable {k G L : Type*} [CommRing k] [Group G] [AddCommGroup L] [Module k L]

/-- The $k$-submodule $L^H \le L$ of vectors fixed by all $g \in H$ under `Ad`. -/
noncomputable def subgroupInvariants (Ad : _root_.Representation k G L) (H : Subgroup G) :
    Submodule k L := _root_.Representation.invariants (Ad.comp H.subtype)

/-- Definitional unfolding of `PaperLib.Representation.subgroupInvariants`. -/
lemma subgroupInvariants_def (Ad : _root_.Representation k G L) (H : Subgroup G) :
    subgroupInvariants Ad H = _root_.Representation.invariants (Ad.comp H.subtype) := by rfl

/-- Membership characterization for `PaperLib.Representation.subgroupInvariants`. -/
@[grind =] theorem mem_subgroupInvariants_iff {Ad : _root_.Representation k G L} {H : Subgroup G}
    {x : L} : x ∈ subgroupInvariants Ad H ↔ ∀ g ∈ H, Ad g x = x := by
  simp [subgroupInvariants_def]

/-- The invariant subspace of $\bot \le G$ is $\top$. -/
@[simp] theorem subgroupInvariants_bot (Ad : _root_.Representation k G L) :
    subgroupInvariants Ad ⊥ = ⊤ := by ext x; simp [mem_subgroupInvariants_iff]

/-- The invariant subspace of $\top \le G$ is `Ad.invariants`. -/
@[simp] theorem subgroupInvariants_top (Ad : _root_.Representation k G L) :
    subgroupInvariants Ad ⊤ = Ad.invariants := by ext x; simp [mem_subgroupInvariants_iff]

/-- Enlarging the subgroup shrinks the submodule of subgroup invariants. -/
theorem subgroupInvariants_anti (Ad : _root_.Representation k G L) :
    Antitone (subgroupInvariants Ad) :=
  fun _ _ h _ hx ↦ mem_subgroupInvariants_iff.mpr fun g hg ↦
    mem_subgroupInvariants_iff.mp hx g (h hg)

/-- Global $G$-invariants are contained in $H$-invariants for every $H \le G$. -/
theorem invariants_le_subgroupInvariants (Ad : _root_.Representation k G L) (H : Subgroup G) :
    Ad.invariants ≤ subgroupInvariants Ad H :=
  subgroupInvariants_top Ad ▸ subgroupInvariants_anti Ad le_top

end SubgroupInvariants

section CentralizerDimDefs
variable {k G L : Type*} [Field k] [Group G] [AddCommGroup L] [Module k L]

/-- The centralizer dimension $d_Z(H) := \dim_k L^H$ of $H \le G$ in `Ad`. -/
noncomputable def centralizerDim (Ad : _root_.Representation k G L) (H : Subgroup G) : ℕ :=
  Module.finrank k (subgroupInvariants Ad H)

/-- Definitional unfolding of `PaperLib.Representation.centralizerDim`. -/
lemma centralizerDim_def (Ad : _root_.Representation k G L) (H : Subgroup G) :
    centralizerDim Ad H = Module.finrank k (subgroupInvariants Ad H) := by rfl

/-- The center dimension $z := \dim_k L^G$ of `Ad`. -/
noncomputable def centerDim (Ad : _root_.Representation k G L) : ℕ :=
  Module.finrank k Ad.invariants

/-- Definitional unfolding of `PaperLib.Representation.centerDim`. -/
lemma centerDim_def (Ad : _root_.Representation k G L) :
    centerDim Ad = Module.finrank k Ad.invariants := by rfl

/-- On $\bot \le G$, `centralizerDim` equals $\dim_k L$. -/
@[simp] theorem centralizerDim_bot (Ad : _root_.Representation k G L) :
    centralizerDim Ad ⊥ = Module.finrank k L := by
  rw [centralizerDim_def, subgroupInvariants_bot, finrank_top]

/-- On $\top \le G$, `centralizerDim` equals `centerDim Ad`. -/
@[simp] theorem centralizerDim_top (Ad : _root_.Representation k G L) :
    centralizerDim Ad ⊤ = centerDim Ad := by
  rw [centralizerDim_def, centerDim_def, subgroupInvariants_top]

end CentralizerDimDefs

section CentralizerDimFinite
variable {k G L : Type*} [Field k] [Group G] [AddCommGroup L] [Module k L] [FiniteDimensional k L]

/-- `PaperLib.Representation.centralizerDim` is antitone on finite-dimensional representations. -/
theorem centralizerDim_anti (Ad : _root_.Representation k G L) : Antitone (centralizerDim Ad) :=
  fun _ _ h ↦ Submodule.finrank_mono (subgroupInvariants_anti Ad h)

/-- For every $H \le G$, `centerDim Ad ≤ centralizerDim Ad H`. -/
theorem centerDim_le_centralizerDim (Ad : _root_.Representation k G L) (H : Subgroup G) :
    centerDim Ad ≤ centralizerDim Ad H :=
  centralizerDim_top Ad ▸ centralizerDim_anti Ad le_top

/-- The center dimension `centerDim Ad` never exceeds $\dim_k L$. -/
theorem centerDim_le_finrank (Ad : _root_.Representation k G L) :
    centerDim Ad ≤ Module.finrank k L :=
  centralizerDim_bot Ad ▸ centerDim_le_centralizerDim Ad ⊥

end CentralizerDimFinite
end Representation

namespace IsIrreducible
section TopologicalAvoidance

/-- An irreducible subset $Y \subseteq \overline{S}$ not contained in any member of a finite closed
family $\mathcal{F}$ witnesses a point $s \in S$ avoiding all $P \in \mathcal{F}$. -/
theorem exists_mem_forall_notMem_of_subset_closure {X : Type*} [TopologicalSpace X]
    {Y S : Set X} {F : Set (Set X)} (hY : _root_.IsIrreducible Y) (hSY : Y ⊆ closure S)
    (hF_fin : F.Finite) (hF_closed : ∀ ⦃P : Set X⦄, P ∈ F → IsClosed P)
    (hF_not_sub : ∀ ⦃P : Set X⦄, P ∈ F → ¬ Y ⊆ P) :
    ∃ s ∈ S, ∀ P ∈ F, s ∉ P := by
  by_contra! hcov
  have hU_closed : IsClosed (⋃₀ F) :=
    Set.sUnion_eq_biUnion ▸ hF_fin.isClosed_biUnion fun P hP ↦ hF_closed hP
  have hY_sub : Y ⊆ ⋃₀ (hF_fin.toFinset : Set (Set X)) :=
    hF_fin.coe_toFinset.symm ▸
      hSY.trans (closure_minimal (fun s hs ↦ Set.mem_sUnion.mpr (hcov s hs)) hU_closed)
  obtain ⟨P, hPm, hYP⟩ := isIrreducible_iff_sUnion_isClosed.mp hY hF_fin.toFinset
    (fun P hP ↦ hF_closed (hF_fin.mem_toFinset.mp hP)) hY_sub
  exact hF_not_sub (hF_fin.mem_toFinset.mp hPm) hYP

end TopologicalAvoidance
end IsIrreducible

namespace TitsSystem

section SteinbergRegularity

/-- Mixin compatibility between `T : TauCeti.TitsSystem G` and finite-dimensional `Ad`: invariant
collapse when $Z_G(H) = Z(G)$ and commutative bound $r + z \le d_Z(H)$. -/
class IsReductiveAdjointPair {G k L : Type*} [Group G] [Field k] [AddCommGroup L] [Module k L]
    [FiniteDimensional k L] (T : TauCeti.TitsSystem G) (Ad : _root_.Representation k G L) :
    Prop where
  /-- Collapse of subgroup invariants to global invariants whenever $Z_G(H) = Z(G)$. -/
  subgroupInvariants_eq_invariants_of_centralizer_eq_center :
    ∀ ⦃H : Subgroup G⦄, Subgroup.centralizer (H : Set G) = Subgroup.center G →
      Representation.subgroupInvariants Ad H = Ad.invariants
  /-- Minimal centralizer-dimension bound $r + z \le d_Z(H)$ for commutative $H \le G$. -/
  rank_add_centerDim_le_centralizerDim_of_comm :
    ∀ ⦃H : Subgroup G⦄, (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) →
      Nat.card T.simple + Representation.centerDim Ad ≤ Representation.centralizerDim Ad H

/-- Characterization of `PaperLib.TitsSystem.IsReductiveAdjointPair`. -/
@[grind =] theorem isReductiveAdjointPair_iff {G k L : Type*} [Group G] [Field k]
    [AddCommGroup L] [Module k L] [FiniteDimensional k L] (T : TauCeti.TitsSystem G)
    (Ad : _root_.Representation k G L) :
    IsReductiveAdjointPair T Ad ↔
      (∀ ⦃H : Subgroup G⦄, Subgroup.centralizer (H : Set G) = Subgroup.center G →
        Representation.subgroupInvariants Ad H = Ad.invariants) ∧
      (∀ ⦃H : Subgroup G⦄, (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) →
        Nat.card T.simple + Representation.centerDim Ad ≤ Representation.centralizerDim Ad H) :=
  ⟨fun h ↦ ⟨h.subgroupInvariants_eq_invariants_of_centralizer_eq_center,
      h.rank_add_centerDim_le_centralizerDim_of_comm⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

/-- $H \le G$ is *Steinberg regular* if $H$ is commutative and $d_Z(H) = r + z$. -/
def IsSteinbergRegular {G k L : Type*} [Group G] [Field k] [AddCommGroup L] [Module k L]
    (T : TauCeti.TitsSystem G) (Ad : _root_.Representation k G L) (H : Subgroup G) : Prop :=
  (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧
    Representation.centralizerDim Ad H = Nat.card T.simple + Representation.centerDim Ad

/-- Characterization of `PaperLib.TitsSystem.IsSteinbergRegular`. -/
@[grind =] theorem isSteinbergRegular_iff {G k L : Type*} [Group G] [Field k]
    [AddCommGroup L] [Module k L] {T : TauCeti.TitsSystem G} {Ad : _root_.Representation k G L}
    {H : Subgroup G} :
    IsSteinbergRegular T Ad H ↔
      (∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ∧
        Representation.centralizerDim Ad H = Nat.card T.simple + Representation.centerDim Ad :=
  Iff.rfl

variable {G k L : Type*} [Group G] [Field k] [AddCommGroup L] [Module k L] [FiniteDimensional k L]

/-- In a reductive adjoint pair `(T, Ad)`, the rank plus center dimension is at most $\dim_k L$. -/
theorem rank_add_centerDim_le_finrank (T : TauCeti.TitsSystem G)
    (Ad : _root_.Representation k G L) [IsReductiveAdjointPair T Ad] :
    Nat.card T.simple + Representation.centerDim Ad ≤ Module.finrank k L := by
  rw [← Representation.centralizerDim_bot Ad]
  exact IsReductiveAdjointPair.rank_add_centerDim_le_centralizerDim_of_comm (T := T) fun x hx _ _ ↦
    by rw [Subgroup.mem_bot.mp hx]; simp

/-- In a reductive adjoint pair `(T, Ad)`, $Z_G(H) = Z(G)$ gives `centralizerDim H = centerDim`. -/
theorem centralizerDim_eq_centerDim_of_centralizer_eq_center (T : TauCeti.TitsSystem G)
    (Ad : _root_.Representation k G L) [IsReductiveAdjointPair T Ad] {H : Subgroup G}
    (hH : Subgroup.centralizer (H : Set G) = Subgroup.center G) :
    Representation.centralizerDim Ad H = Representation.centerDim Ad := by
  rw [Representation.centralizerDim_def, Representation.centerDim_def,
    IsReductiveAdjointPair.subgroupInvariants_eq_invariants_of_centralizer_eq_center (T := T) hH]

/-- Under `HasParabolicCentralizers` and `IsReductiveAdjointPair`, irreducible $H$ has
`centralizerDim Ad H = centerDim Ad`. -/
theorem IsIrreducibleSubgroup.centralizerDim_eq_centerDim {T : TauCeti.TitsSystem G}
    [HasParabolicCentralizers T] (Ad : _root_.Representation k G L) [IsReductiveAdjointPair T Ad]
    {H : Subgroup G} (hH : IsIrreducibleSubgroup T H) :
    Representation.centralizerDim Ad H = Representation.centerDim Ad :=
  centralizerDim_eq_centerDim_of_centralizer_eq_center T Ad hH.centralizer_eq_center

/-- Under `HasParabolicCentralizers` and `IsReductiveAdjointPair`, irreducible $\rho$ has
`centralizerDim Ad ρ.range = centerDim Ad`. -/
theorem IsIrreducibleRep.centralizerDim_range_eq_centerDim {T : TauCeti.TitsSystem G}
    [HasParabolicCentralizers T] (Ad : _root_.Representation k G L) [IsReductiveAdjointPair T Ad]
    {Γ : Type*} [Group Γ] {ρ : Γ →* G} (hρ : IsIrreducibleRep T ρ) :
    Representation.centralizerDim Ad ρ.range = Representation.centerDim Ad :=
  IsIrreducibleSubgroup.centralizerDim_eq_centerDim (T := T) Ad hρ

/-- For commutative $H \le G$, `IsSteinbergRegular` holds iff `centralizerDim H ≤ r + z`. -/
theorem isSteinbergRegular_iff_centralizerDim_le {T : TauCeti.TitsSystem G}
    {Ad : _root_.Representation k G L} [IsReductiveAdjointPair T Ad] {H : Subgroup G}
    (hcomm : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) :
    IsSteinbergRegular T Ad H ↔
      Representation.centralizerDim Ad H ≤ Nat.card T.simple + Representation.centerDim Ad :=
  ⟨fun h ↦ h.2.le, fun hle ↦ ⟨hcomm, le_antisymm hle
    (IsReductiveAdjointPair.rank_add_centerDim_le_centralizerDim_of_comm hcomm)⟩⟩

/-- Under `Subgroup.IsBorelTorusLevi B L_tor U`, Steinberg regularity of $L_{\mathrm{tor}}$ gives
`centralizerDim Ad B ≤ Nat.card T.simple + centerDim Ad`. -/
theorem IsSteinbergRegular.centralizerDim_borel_le {T : TauCeti.TitsSystem G}
    {Ad : _root_.Representation k G L} {B L_tor U : Subgroup G}
    [hBTL : Subgroup.IsBorelTorusLevi B L_tor U] (hreg : IsSteinbergRegular T Ad L_tor) :
    Representation.centralizerDim Ad B ≤ Nat.card T.simple + Representation.centerDim Ad :=
  (Representation.centralizerDim_anti Ad hBTL.torus_le_borel).trans hreg.2.le

end SteinbergRegularity

section Drilling
variable {G : Type*} [Group G]

/-- **Steinberg–Humphreys finiteness**: finitely many Borels above $H$ covering maximal parabolics
above $H$ implies finitely many maximal parabolics above $H$. -/
theorem finite_isMaximalParabolic_ge_of_finite_isBorel {T : TauCeti.TitsSystem G} [Finite T.simple]
    {H : Subgroup G} (hB : {B' : Subgroup G | IsBorel T B' ∧ H ≤ B'}.Finite)
    (hMB : ∀ ⦃M : Subgroup G⦄, IsMaximalParabolic T M → H ≤ M →
      ∃ B', IsBorel T B' ∧ H ≤ B' ∧ B' ≤ M) :
    {M : Subgroup G | IsMaximalParabolic T M ∧ H ≤ M}.Finite :=
  (hB.biUnion fun _ hB' ↦ finite_isMaximalParabolic_ge_of_isBorel hB'.1).subset fun _ hM ↦
    let ⟨_, hBm, hHB, hBM⟩ := hMB hM.1 hM.2; Set.mem_biUnion ⟨hBm, hHB⟩ ⟨hM.1, hBM⟩

/-- A unique Borel $B \ge H$ covering maximal parabolics above $H$ gives `Nat.card T.simple`
maximal parabolics above $H$. -/
theorem ncard_isMaximalParabolic_ge_of_unique_isBorel {T : TauCeti.TitsSystem G} [Finite T.simple]
    {H B : Subgroup G} (hB_unique : {B' : Subgroup G | IsBorel T B' ∧ H ≤ B'} = {B})
    (hMB : ∀ ⦃M : Subgroup G⦄, IsMaximalParabolic T M → H ≤ M →
      ∃ B', IsBorel T B' ∧ H ≤ B' ∧ B' ≤ M) :
    {M : Subgroup G | IsMaximalParabolic T M ∧ H ≤ M}.ncard = Nat.card T.simple := by
  have hB_mem : IsBorel T B ∧ H ≤ B := (Set.ext_iff.mp hB_unique B).mpr rfl
  have hset : {M : Subgroup G | IsMaximalParabolic T M ∧ H ≤ M} =
      {M : Subgroup G | IsMaximalParabolic T M ∧ B ≤ M} := by
    ext M; refine ⟨fun hM ↦ ⟨hM.1, ?_⟩, fun hM ↦ ⟨hM.1, hB_mem.2.trans hM.2⟩⟩
    obtain ⟨B', hB', hHB', hB'M⟩ := hMB hM.1 hM.2
    exact ((Set.ext_iff.mp hB_unique B').mp ⟨hB', hHB'⟩) ▸ hB'M
  exact hset ▸ ncard_isMaximalParabolic_ge_of_isBorel hB_mem.1

/-- **Algebraic drilling**: avoiding all maximal parabolics above $H$ makes
$H \sqcup \langle g \rangle$ irreducible. -/
theorem isIrreducibleSubgroup_sup_zpowers_of_forall_notMem {T : TauCeti.TitsSystem G}
    {H : Subgroup G} {g : G}
    (hg : ∀ ⦃M : Subgroup G⦄, IsMaximalParabolic T M → H ≤ M → g ∉ M) :
    IsIrreducibleSubgroup T (H ⊔ Subgroup.zpowers g) :=
  isIrreducibleSubgroup_iff_forall_isMaximalParabolic.mpr fun _ hM hle ↦
    hg hM (le_sup_left.trans hle) ((le_sup_right.trans hle) (Subgroup.mem_zpowers g))

private lemma exists_isIrreducibleSubgroup_sup_zpowers_of_not_le [TopologicalSpace G]
    {T : TauCeti.TitsSystem G} {Γ : Type*} [Group Γ] {ρ : Γ →* G} {H : Subgroup G}
    {Δ : Subgroup Γ} (hΔ_irr : IsIrreducibleSubgroup T (Δ.map ρ))
    (hfin : {M : Subgroup G | IsMaximalParabolic T M ∧ H ≤ M}.Finite)
    (hclosed : ∀ ⦃M : Subgroup G⦄, IsMaximalParabolic T M → H ≤ M → IsClosed (M : Set G))
    (hirr : _root_.IsIrreducible (closure (Δ.map ρ : Set G))) :
    ∃ γ : Γ, IsIrreducibleSubgroup T (H ⊔ Subgroup.zpowers (ρ γ)) := by
  obtain ⟨g, hgS, hgF⟩ :=
    PaperLib.IsIrreducible.exists_mem_forall_notMem_of_subset_closure hirr Set.Subset.rfl
      (hfin.image fun M : Subgroup G ↦ (M : Set G))
      (by rintro _ ⟨M, ⟨hM, hHM⟩, rfl⟩; exact hclosed hM hHM)
      (by
        rintro _ ⟨M, ⟨hM, _⟩, rfl⟩ hsub
        exact hΔ_irr hM.isProperParabolic (subset_closure.trans hsub))
  obtain ⟨γ, _, rfl⟩ := Subgroup.mem_map.mp hgS
  exact ⟨γ, isIrreducibleSubgroup_sup_zpowers_of_forall_notMem fun M hM hHM hγM ↦
    hgF (M : Set G) ⟨M, ⟨hM, hHM⟩, rfl⟩ hγM⟩

/-- **Strongly irreducible Zariski-drilling curve selection** when $\overline{\rho(\Delta)}$ is
irreducible for a finite-index $\Delta \le \Gamma$. -/
theorem exists_isIrreducibleSubgroup_sup_zpowers_of_isStronglyIrreducibleRep [TopologicalSpace G]
    {T : TauCeti.TitsSystem G} {Γ : Type*} [Group Γ] {ρ : Γ →* G} {H : Subgroup G}
    (hρ : IsStronglyIrreducibleRep T ρ)
    (hfin : {M : Subgroup G | IsMaximalParabolic T M ∧ H ≤ M}.Finite)
    (hclosed : ∀ ⦃M : Subgroup G⦄, IsMaximalParabolic T M → H ≤ M → IsClosed (M : Set G))
    {Δ : Subgroup Γ} (hΔ : Δ.FiniteIndex)
    (hirr : _root_.IsIrreducible (closure (Δ.map ρ : Set G))) :
    ∃ γ : Γ, IsIrreducibleSubgroup T (H ⊔ Subgroup.zpowers (ρ γ)) :=
  exists_isIrreducibleSubgroup_sup_zpowers_of_not_le (hρ hΔ) hfin hclosed hirr

/-- **Irreducible Zariski-drilling curve selection** when $\overline{\rho(\Gamma)}$ is irreducible
in $G$. -/
theorem exists_isIrreducibleSubgroup_sup_zpowers_of_isIrreducibleRep [TopologicalSpace G]
    {T : TauCeti.TitsSystem G} {Γ : Type*} [Group Γ] {ρ : Γ →* G} {H : Subgroup G}
    (hρ : IsIrreducibleRep T ρ)
    (hfin : {M : Subgroup G | IsMaximalParabolic T M ∧ H ≤ M}.Finite)
    (hclosed : ∀ ⦃M : Subgroup G⦄, IsMaximalParabolic T M → H ≤ M → IsClosed (M : Set G))
    (hirr : _root_.IsIrreducible (closure (ρ.range : Set G))) :
    ∃ γ : Γ, IsIrreducibleSubgroup T (H ⊔ Subgroup.zpowers (ρ γ)) :=
  exists_isIrreducibleSubgroup_sup_zpowers_of_not_le (Δ := ⊤)
    (by rwa [Subgroup.map_top]) hfin hclosed (by rwa [Subgroup.map_top])

end Drilling

section Witnesses

/-- The tautological rank-0 Tits system $(\top, \top, \emptyset)$ on an arbitrary group $G$. -/
@[expose] def rankZero (G : Type*) [Group G] : TauCeti.TitsSystem G where
  subgroupB := ⊤
  subgroupN := ⊤
  closure_subgroupB_union_subgroupN := by simp
  intersection_normal := ⟨fun _ _ _ ↦ Subgroup.mem_top _⟩
  simple := ∅
  closure_simple := eq_top_iff.mpr fun q _ ↦ by
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective q
    exact ((QuotientGroup.eq_one_iff n).mpr (Subgroup.mem_top _)) ▸ Subgroup.one_mem _
  exists_simpleRep_mul_self_mem _ hs := False.elim hs
  mul_doubleCoset_subset _ hs := False.elim hs
  exists_conj_not_mem _ hs := False.elim hs

/-- The Borel subgroup of `rankZero G` is $\top$. -/
@[simp] theorem rankZero_subgroupB (G : Type*) [Group G] : (rankZero G).subgroupB = ⊤ := rfl

/-- The monomial subgroup $N$ of `rankZero G` is $\top$. -/
@[simp] theorem rankZero_subgroupN (G : Type*) [Group G] : (rankZero G).subgroupN = ⊤ := rfl

/-- The simple-reflection set of `rankZero G` is empty. -/
@[simp] theorem rankZero_simple (G : Type*) [Group G] : (rankZero G).simple = ∅ := rfl

/-- On any commutative group $A$, `rankZero A` satisfies `HasParabolicCentralizers`. -/
instance instHasParabolicCentralizersRankZero (A : Type*) [CommGroup A] :
    HasParabolicCentralizers (rankZero A) where
  exists_isProperParabolic_centralizer_le _ hg :=
    False.elim (hg (Subgroup.mem_center_iff.mpr fun x ↦ mul_comm x _))

/-- On any commutative group $A$ and finite-dimensional $L$, `(rankZero A, 1)` is a reductive
adjoint pair. -/
instance instIsReductiveAdjointPairRankZeroTrivial (A k L : Type*) [CommGroup A] [Field k]
    [AddCommGroup L] [Module k L] [FiniteDimensional k L] :
    IsReductiveAdjointPair (rankZero A) (1 : _root_.Representation k A L) where
  subgroupInvariants_eq_invariants_of_centralizer_eq_center _ _ := by
    ext v; simp [Representation.mem_subgroupInvariants_iff]
  rank_add_centerDim_le_centralizerDim_of_comm H _ := by
    have hempty : IsEmpty (rankZero A).simple := by rw [rankZero_simple]; infer_instance
    rw [Nat.card_eq_zero.mpr (Or.inl hempty), zero_add]
    exact Representation.centerDim_le_centralizerDim (1 : _root_.Representation k A L) H

/-- Positive and negative witnesses on the nontrivial group `Multiplicative ℤ` and space `ℚ`. -/
private theorem exists_rankZero_multiplicativeInt_witnesses :
    HasParabolicCentralizers (rankZero (Multiplicative ℤ)) ∧
      IsReductiveAdjointPair (rankZero (Multiplicative ℤ))
        (1 : _root_.Representation ℚ (Multiplicative ℤ) ℚ) ∧
      IsSteinbergRegular (rankZero (Multiplicative ℤ))
        (1 : _root_.Representation ℚ (Multiplicative ℤ) ℚ) ⊤ ∧
      IsStronglyIrreducibleRep (rankZero (Multiplicative ℤ))
        (_root_.MonoidHom.id (Multiplicative ℤ)) ∧
      ¬ IsParabolic (rankZero (Multiplicative ℤ)) ⊥ ∧
      ¬ IsBorel (rankZero (Multiplicative ℤ)) ⊥ := by
  refine ⟨inferInstance, inferInstance, ⟨fun x _ y _ ↦ mul_comm x y, ?_⟩, ?_, ?_, ?_⟩
  · have hempty : IsEmpty (rankZero (Multiplicative ℤ)).simple := by
      rw [rankZero_simple]; infer_instance
    rw [Representation.centralizerDim_top (1 : _root_.Representation ℚ (Multiplicative ℤ) ℚ),
      Nat.card_eq_zero.mpr (Or.inl hempty), zero_add]
  · intro _ _ _ hP _; obtain ⟨_, ⟨g, rfl⟩, hle⟩ := hP.1
    exact hP.ne_top (top_le_iff.mp (le_trans (fun x _ ↦ by simp [borelConj_def]) hle))
  · rintro ⟨_, ⟨g, rfl⟩, hle⟩
    exact bot_ne_top (top_le_iff.mp (le_trans (fun x _ ↦ by simp [borelConj_def]) hle))
  · rintro ⟨g, hg⟩; apply top_ne_bot (α := Subgroup (Multiplicative ℤ))
    ext x; simpa [borelConj_def] using SetLike.ext_iff.mp hg.symm x

/-- Non-tautology witness for `HasParabolicCentralizers` on `Equiv.Perm (Fin 3)`. -/
theorem not_hasParabolicCentralizers_rankZero_permFinThree :
    ¬ HasParabolicCentralizers (rankZero (Equiv.Perm (Fin 3))) := by
  intro h
  have hnc : Equiv.swap (0 : Fin 3) 1 ∉ Subgroup.center (Equiv.Perm (Fin 3)) := by
    rw [Subgroup.mem_center_iff]; intro hcomm
    have happ := Equiv.Perm.ext_iff.mp (hcomm (Equiv.swap 1 2)) 1
    revert happ; decide
  obtain ⟨P, hP, _⟩ := h.exists_isProperParabolic_centralizer_le hnc
  obtain ⟨_, ⟨g, rfl⟩, hle⟩ := hP.1
  exact hP.ne_top (top_le_iff.mp (le_trans (fun x _ ↦ by simp [borelConj_def]) hle))

private abbrev permFinThreeB : Subgroup (Equiv.Perm (Fin 3)) :=
  _root_.MulAction.stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3)

private abbrev permFinThreeN : Subgroup (Equiv.Perm (Fin 3)) :=
  _root_.MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)

private instance instNormalPermFinThreeB : (permFinThreeB.subgroupOf permFinThreeN).Normal :=
  ⟨fun ⟨x, hxN⟩ hx ⟨y, hyN⟩ ↦ by
    rw [Subgroup.mem_subgroupOf, _root_.MulAction.mem_stabilizer_iff] at hx ⊢
    rw [_root_.MulAction.mem_stabilizer_iff] at hxN hyN
    change (y * x * y⁻¹) (0 : Fin 3) = 0; revert hx hxN hyN; revert x y; decide⟩

private lemma permFinThree_bruhat (g : Equiv.Perm (Fin 3)) :
    g ∈ permFinThreeB ∨
      g ∈ DoubleCoset.doubleCoset (Equiv.swap (0 : Fin 3) 1) permFinThreeB permFinThreeB := by
  by_cases h0 : g 0 = 0
  · exact Or.inl h0
  · let b₁ : Equiv.Perm (Fin 3) := if g 0 = 1 then 1 else Equiv.swap 1 2
    refine Or.inr (DoubleCoset.mem_doubleCoset.mpr ⟨b₁, ?_, Equiv.swap 0 1 * (b₁ * g), ?_, ?_⟩)
    · change b₁ (0 : Fin 3) = 0; dsimp [b₁]; revert h0; revert g; decide
    · change (Equiv.swap (0 : Fin 3) 1 * (b₁ * g)) (0 : Fin 3) = 0
      dsimp [b₁]; revert h0; revert g; decide
    · dsimp [b₁]; revert h0; revert g; decide

/-- The canonical rank-1 Tits system on the nontrivial group `Equiv.Perm (Fin 3)`. -/
private def permFinThree : TauCeti.TitsSystem (Equiv.Perm (Fin 3)) :=
  TauCeti.TitsSystem.ofRankOne permFinThreeB permFinThreeN
    ⟨Equiv.swap (0 : Fin 3) 1, by rw [_root_.MulAction.mem_stabilizer_iff]; decide⟩
    (by rw [_root_.MulAction.mem_stabilizer_iff]; decide)
    (fun x hxN ↦ by
      simp only [_root_.MulAction.mem_stabilizer_iff] at hxN ⊢; revert hxN; revert x; decide)
    ⟨Equiv.swap 1 2, by rw [_root_.MulAction.mem_stabilizer_iff]; decide,
      by rw [_root_.MulAction.mem_stabilizer_iff]; decide⟩
    permFinThree_bruhat

/-- Positive and negative witnesses on the nontrivial rank-1 Tits system `permFinThree`. -/
private theorem permFinThree_witnesses :
    IsMaximalParabolic permFinThree permFinThree.subgroupB ∧
      IsProperParabolic permFinThree permFinThree.subgroupB ∧
      ¬ IsMaximalParabolic permFinThree ⊤ ∧
      ¬ IsProperParabolic permFinThree ⊤ ∧
      IsIrreducibleSubgroup permFinThree ⊤ ∧
      ¬ IsIrreducibleSubgroup permFinThree permFinThree.subgroupB ∧
      IsIrreducibleRep permFinThree (_root_.MonoidHom.id (Equiv.Perm (Fin 3))) ∧
      ¬ IsIrreducibleRep permFinThree permFinThree.subgroupB.subtype ∧
      ¬ IsStronglyIrreducibleRep permFinThree permFinThree.subgroupB.subtype ∧
      ¬ IsReductiveAdjointPair permFinThree
          (1 : _root_.Representation ℚ (Equiv.Perm (Fin 3)) ℚ) ∧
      ¬ IsSteinbergRegular permFinThree
          (1 : _root_.Representation ℚ (Equiv.Perm (Fin 3)) ℚ) ⊥ := by
  have hS_sing : ∃ w, permFinThree.simple = {w} := by
    dsimp [permFinThree]; exact ⟨_, TauCeti.TitsSystem.ofRankOne_simple⟩
  obtain ⟨s₀, hS_eq⟩ := hS_sing
  have hs₀ : s₀ ∈ permFinThree.simple := hS_eq ▸ Set.mem_singleton s₀
  have hS_sub : Subsingleton permFinThree.simple := by rw [hS_eq]; infer_instance
  have hcompl : ({⟨s₀, hs₀⟩}ᶜ : Set permFinThree.simple) = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦ ht (Subsingleton.elim t ⟨s₀, hs₀⟩)
  have hB_eq : permFinThree.subgroupB =
      (permFinThree.standardParabolic {⟨s₀, hs₀⟩}ᶜ).map (MulAut.conj 1).toMonoidHom := by
    rw [hcompl, permFinThree.standardParabolic_empty, ← borelConj_def, borelConj_one]
  have hmaxB : IsMaximalParabolic permFinThree permFinThree.subgroupB :=
    (isMaximalParabolic_and_borelConj_le_iff.mpr ⟨⟨s₀, hs₀⟩, hB_eq⟩).1
  have hcardS : Nat.card permFinThree.simple = 1 := by
    have : Unique permFinThree.simple := ⟨⟨⟨s₀, hs₀⟩⟩, fun a ↦ Subsingleton.elim a _⟩
    exact Nat.card_unique
  have htriv_inv : (1 : _root_.Representation ℚ (Equiv.Perm (Fin 3)) ℚ).invariants = ⊤ := by
    ext x; simp
  have hcenter :
      Representation.centerDim (1 : _root_.Representation ℚ (Equiv.Perm (Fin 3)) ℚ) = 1 := by
    rw [Representation.centerDim_def, htriv_inv, finrank_top, Module.finrank_self]
  refine ⟨hmaxB, hmaxB.isProperParabolic, fun h ↦ h.ne_top rfl, fun h ↦ h.ne_top rfl,
    isIrreducibleSubgroup_top permFinThree, fun h ↦ h hmaxB.isProperParabolic le_rfl, ?_,
    fun h ↦ h hmaxB.isProperParabolic (by simp),
    fun h ↦ h.isIrreducibleRep hmaxB.isProperParabolic (by simp), fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [IsIrreducibleRep, _root_.MonoidHom.range_eq_top.mpr Function.surjective_id]
    exact isIrreducibleSubgroup_top permFinThree
  · have hle := rank_add_centerDim_le_finrank permFinThree
      (1 : _root_.Representation ℚ (Equiv.Perm (Fin 3)) ℚ)
    rw [hcardS, hcenter, Module.finrank_self] at hle; omega
  · have hdim := h.2
    rw [Representation.centralizerDim_bot (1 : _root_.Representation ℚ (Equiv.Perm (Fin 3)) ℚ),
      Module.finrank_self, hcardS, hcenter] at hdim; omega

/-- Positive Borel and parabolic subgroup witnesses on the nontrivial rank-1 Tits system
`permFinThree`. -/
private theorem permFinThree_borel_parabolic_witnesses :
    IsBorel permFinThree permFinThree.subgroupB ∧
      IsParabolic permFinThree permFinThree.subgroupB :=
  ⟨isBorel_subgroupB permFinThree, (isBorel_subgroupB permFinThree).isParabolic⟩

end Witnesses
end TitsSystem

end PaperLib
end
