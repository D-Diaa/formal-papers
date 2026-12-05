module

public import PaperLib.RepresentationTheory.Quiver.DyckPathCategory
public import PaperLib.RepresentationTheory.Quiver.IntervalHom

import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Abelian.Transfer
import Mathlib.CategoryTheory.Equivalence
import Mathlib.Data.Finset.Card

/-!
# Categorical Equivalence Between Peak Dyck Path Subcategories and Type-A Quiver Representations

Proves unconditionally under standard Lean axioms that for every field `k`, integer `n ≥ 2`, and
edge orientation `dir : Fin (n - 2) → Bool` of the Dynkin diagram $\mathbb{A}_{n-1}$, there is an
explicit admissible shift relation `admissibleDyckShiftRel n hn dir` on semilength-`n` Dyck words
such that the `(n - 1)`-peak full subcategory `dyckPathPeakSubcat k (admissibleDyckShiftRel n hn
dir)` ($\mathfrak{C}_{2n}$) is categorically equivalent to the abelian category `FinDimPathRep k
dir` of pointwise finite-dimensional `k`-representations of `TauCeti.OrientedPathQuiver (n - 2)
dir`, and hence is itself an abelian category.

## Main declarations

* `RepresentationTheory.mem_dyckSupp_intervalToDyckWord`: identifies `dyckSupp` of the
  `(n - 1)`-peak Dyck word `intervalToDyckWord n a b` with the closed vertex interval `[a, b]`.
* `RepresentationTheory.peakGenToPair`, `RepresentationTheory.pairToPeakGen`: inverse bijections
  between `(n - 1)`-peak Dyck generators and ordered interval pairs.
* `RepresentationTheory.IsAdmissibleShiftStep`, `RepresentationTheory.admissibleDyckShiftRel`:
  canonical elementary shift relation $R_{\mathrm{dir}}$ on semilength-`n` Dyck words associated to
  an oriented path quiver of type $\mathbb{A}_{n-1}$.
* `RepresentationTheory.dyckPathPeakSubcatEquivFinDimQuiverRep`: categorical equivalence
  $\mathfrak{C}_{2n} \simeq \mathrm{rep}_k(Q)$ under standard Lean axioms.
* `RepresentationTheory.abelian_dyckPathPeakSubcat`: abelianness of $\mathfrak{C}_{2n}$ under
  standard Lean axioms.
-/

public section

universe u

open DyckStep CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace RepresentationTheory

/-! ### 1. Block Support of `(n - 1)`-Peak Interval Dyck Words -/

/-- For `2 ≤ n` and `0 ≤ a ≤ b ≤ n - 2`, the block support `dyckSupp n` of
`intervalToDyckWord n a b` is precisely the closed vertex interval `[a, b]`. -/
theorem mem_dyckSupp_intervalToDyckWord {n a b : ℕ} (hn : 2 ≤ n) (hab : a ≤ b)
    (hb : b ≤ n - 2) (q : Fin (n - 1)) :
    q ∈ dyckSupp n ⟨TauCeti.OrientedPathQuiver.intervalToDyckWord n a b,
      TauCeti.OrientedPathQuiver.semilength_intervalToDyckWord n a b hn hab hb⟩ ↔
      a ≤ q.val ∧ q.val ≤ b := by
  have hq := q.isLt; rw [mem_dyckSupp, dyckBlock_def]
  simp only [TauCeti.OrientedPathQuiver.toList_intervalToDyckWord]
  rw [TauCeti.OrientedPathQuiver.intervalToDyckList_getElem? n a b (2 * q.val + 1) hn hab hb
    (by omega)]
  by_cases h1 : 2 * q.val + 1 < 2 * a
  · rw [ite_eq_left h1, ite_eq_right (by omega : (2 * q.val + 1) % 2 ≠ 0)]; simp; omega
  · rw [ite_eq_right h1, ite_eq_right (by omega : 2 * q.val + 1 ≠ 2 * a)]
    by_cases h2 : 2 * q.val + 1 < 2 * b + 3
    · rw [ite_eq_left h2, ite_eq_left (by omega : (2 * q.val + 1 - 2 * a - 1) % 2 = 0)]; simp; omega
    · rw [ite_eq_right h2]
      by_cases h3 : 2 * q.val + 1 = 2 * b + 3
      · rw [ite_eq_left h3]; simp; omega
      · rw [ite_eq_right h3, ite_eq_right (by omega : (2 * q.val + 1 - 2 * b - 4) % 2 ≠ 0)]
        simp; omega

/-! ### 2. Admissible Shift Relation, Grid Path Normalization, and Categorical Equivalence -/

section SubcategoryEquiv

/-- Decode an `(n - 1)`-peak semilength-`n` Dyck generator into its unique interval pair
`0 ≤ a ≤ b ≤ n - 2`. -/
noncomputable def peakGenToPair {n : ℕ} (hn : 2 ≤ n) (p : DyckPathGen n)
    (hp : p.1.peakCount = n - 1) : { x : Fin (n - 1) × Fin (n - 1) // x.1 ≤ x.2 } :=
  (TauCeti.OrientedPathQuiver.intervalPairEquivDyckWordPeakSubOne n hn).symm ⟨p.1, p.2, hp⟩

/-- Encode an interval pair `0 ≤ a ≤ b ≤ n - 2` into an `(n - 1)`-peak semilength-`n` Dyck
generator. -/
noncomputable def pairToPeakGen {n : ℕ} (hn : 2 ≤ n)
    (x : { x : Fin (n - 1) × Fin (n - 1) // x.1 ≤ x.2 }) : DyckPathGen n :=
  ⟨(TauCeti.OrientedPathQuiver.intervalPairEquivDyckWordPeakSubOne n hn x).1,
    (TauCeti.OrientedPathQuiver.intervalPairEquivDyckWordPeakSubOne n hn x).2.1⟩

theorem peakCount_pairToPeakGen {n : ℕ} (hn : 2 ≤ n)
    (x : { x : Fin (n - 1) × Fin (n - 1) // x.1 ≤ x.2 }) :
    (pairToPeakGen hn x).1.peakCount = n - 1 :=
  (TauCeti.OrientedPathQuiver.intervalPairEquivDyckWordPeakSubOne n hn x).2.2

@[simp] theorem peakGenToPair_pairToPeakGen {n : ℕ} (hn : 2 ≤ n)
    (x : { x : Fin (n - 1) × Fin (n - 1) // x.1 ≤ x.2 }) :
    peakGenToPair hn (pairToPeakGen hn x) (peakCount_pairToPeakGen hn x) = x :=
  (TauCeti.OrientedPathQuiver.intervalPairEquivDyckWordPeakSubOne n hn).symm_apply_apply x

@[simp] theorem pairToPeakGen_peakGenToPair {n : ℕ} (hn : 2 ≤ n) (p : DyckPathGen n)
    (hp : p.1.peakCount = n - 1) :
    pairToPeakGen hn (peakGenToPair hn p hp) = p := by
  apply Subtype.ext; dsimp [pairToPeakGen, peakGenToPair]
  exact congrArg Subtype.val
    ((TauCeti.OrientedPathQuiver.intervalPairEquivDyckWordPeakSubOne n hn).apply_symm_apply
      ⟨p.1, p.2, hp⟩)

private lemma mem_dyckSupp_of_peak {n : ℕ} (hn : 2 ≤ n) (p : DyckPathGen n)
    (hp : p.1.peakCount = n - 1) (q : Fin (n - 1)) :
    q ∈ dyckSupp n p ↔ (peakGenToPair hn p hp).1.1 ≤ q ∧ q ≤ (peakGenToPair hn p hp).1.2 := by
  set x := peakGenToPair hn p hp
  have hp1_eq : p.1 = TauCeti.OrientedPathQuiver.intervalToDyckWord n x.1.1.val x.1.2.val := by
    rw [← pairToPeakGen_peakGenToPair hn p hp]
    exact TauCeti.OrientedPathQuiver.intervalPairEquivDyckWordPeakSubOne_apply_coe n hn x
  have hx_lt : x.1.2.val ≤ n - 2 := by have := x.1.2.isLt; omega
  rw [show p = ⟨TauCeti.OrientedPathQuiver.intervalToDyckWord n x.1.1.val x.1.2.val,
    TauCeti.OrientedPathQuiver.semilength_intervalToDyckWord n x.1.1.val x.1.2.val hn x.2 hx_lt⟩
    from Subtype.ext hp1_eq]
  exact mem_dyckSupp_intervalToDyckWord hn x.2 hx_lt q

private abbrev toPathFin {n : ℕ} (hn : 2 ≤ n) (x : Fin (n - 1)) : Fin ((n - 2) + 1) :=
  ⟨x.val, by have := x.isLt; omega⟩

private abbrev ofPathFin {n : ℕ} (hn : 2 ≤ n) (x : Fin ((n - 2) + 1)) : Fin (n - 1) :=
  ⟨x.val, by have := x.isLt; omega⟩

/-- Elementary shift step predicate on `DyckPathGen n` induced by `dir : Fin (n - 2) → Bool`. -/
def IsAdmissibleShiftStep (n : ℕ) (hn : 2 ≤ n) (dir : Fin (n - 2) → Bool)
    (p q : DyckPathGen n) : Prop :=
  ∃ (hp : p.1.peakCount = n - 1) (hq : q.1.peakCount = n - 1),
    let u := peakGenToPair hn p hp; let v := peakGenToPair hn q hq
    ((leftRankEquiv dir (toPathFin hn v.1.1)).val =
        (leftRankEquiv dir (toPathFin hn u.1.1)).val + 1 ∧ v.1.2 = u.1.2) ∨
      (v.1.1 = u.1.1 ∧ (rightRankEquiv dir (toPathFin hn v.1.2)).val =
        (rightRankEquiv dir (toPathFin hn u.1.2)).val + 1)

/-- Canonical shift relation $R_{\mathrm{dir}}$ on semilength-`n` Dyck words associated to an
arbitrarily oriented type-$\mathbb{A}_{n-1}$ path quiver `OrientedPathQuiver (n - 2) dir`. -/
def admissibleDyckShiftRel (n : ℕ) (hn : 2 ≤ n) (dir : Fin (n - 2) → Bool) :
    DyckShiftRel n where
  allow p q := PLift (IsAdmissibleShiftStep n hn dir p q)
  nonempty_inter_supp := by
    rintro p q ⟨⟨hp, hq, hstep⟩⟩
    set u := peakGenToPair hn p hp; set v := peakGenToPair hn q hq
    rcases hstep with ⟨_, hdb⟩ | ⟨hca, _⟩
    · exact ⟨u.1.2, Finset.mem_inter.mpr ⟨(mem_dyckSupp_of_peak hn p hp _).mpr ⟨u.2, le_rfl⟩,
        (mem_dyckSupp_of_peak hn q hq _).mpr ⟨v.2.trans hdb.le, hdb.symm.le⟩⟩⟩
    · exact ⟨u.1.1, Finset.mem_inter.mpr ⟨(mem_dyckSupp_of_peak hn p hp _).mpr ⟨le_rfl, u.2⟩,
        (mem_dyckSupp_of_peak hn q hq _).mpr ⟨hca.le, hca.symm.le.trans v.2⟩⟩⟩

private lemma step_fst_peak {n : ℕ} {hn : 2 ≤ n} {dir : Fin (n - 2) → Bool}
    {p q : DyckPathGen n} (e : (admissibleDyckShiftRel n hn dir).allow p q) :
    p.1.peakCount = n - 1 := e.down.1

private lemma step_snd_peak {n : ℕ} {hn : 2 ≤ n} {dir : Fin (n - 2) → Bool}
    {p q : DyckPathGen n} (e : (admissibleDyckShiftRel n hn dir).allow p q) :
    q.1.peakCount = n - 1 := e.down.2.1

private lemma step_validIntervalHom {n : ℕ} {hn : 2 ≤ n} {dir : Fin (n - 2) → Bool}
    {p q : DyckPathGen n} (e : (admissibleDyckShiftRel n hn dir).allow p q) :
    let u := peakGenToPair hn p (step_fst_peak e)
    let v := peakGenToPair hn q (step_snd_peak e)
    ValidIntervalHom dir (toPathFin hn u.1.1) (toPathFin hn u.1.2)
      (toPathFin hn v.1.1) (toPathFin hn v.1.2) := by
  obtain ⟨⟨hp, hq, hstep⟩⟩ := e
  dsimp only at hstep ⊢
  set u := peakGenToPair hn p hp; set v := peakGenToPair hn q hq
  rcases hstep with ⟨hl, hdb⟩ | ⟨hca, hr⟩
  · have hL := (leftRankEquiv_lt_iff dir (toPathFin hn u.1.1) (toPathFin hn v.1.1)).mp
      (by omega)
    exact ⟨by change u.1.1.val ≤ v.1.2.val; rw [hdb]; exact u.2,
      by change v.1.1.val ≤ u.1.2.val; rw [← hdb]; exact v.2, Or.inr hL, Or.inl (by rw [hdb])⟩
  · have hR := (rightRankEquiv_lt_iff dir (toPathFin hn u.1.2) (toPathFin hn v.1.2)).mp
      (by omega)
    exact ⟨by change u.1.1.val ≤ v.1.2.val; rw [← hca]; exact v.2,
      by change v.1.1.val ≤ u.1.2.val; rw [hca]; exact u.2, Or.inl (by rw [hca]), Or.inr hR⟩

private noncomputable def genToRepObj (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n)
    (dir : Fin (n - 2) → Bool) (p : FreeShiftPathCat k (admissibleDyckShiftRel n hn dir)) :
    FinDimPathRep k dir := by
  classical
  exact if hp : p.as.1.peakCount = n - 1 then
    intervalFinDimObj k dir (toPathFin hn (peakGenToPair hn p.as hp).1.1)
      (toPathFin hn (peakGenToPair hn p.as hp).1.2)
  else 0

private lemma genToRepObj_of_peak (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n)
    (dir : Fin (n - 2) → Bool) (p : FreeShiftPathCat k (admissibleDyckShiftRel n hn dir))
    (hp : p.as.1.peakCount = n - 1) :
    genToRepObj k hn dir p =
      intervalFinDimObj k dir (toPathFin hn (peakGenToPair hn p.as hp).1.1)
        (toPathFin hn (peakGenToPair hn p.as hp).1.2) := by
  classical unfold genToRepObj; exact dite_eq_left hp

private noncomputable def edgeToRepHom (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n)
    (dir : Fin (n - 2) → Bool) {p q : DyckShiftQuiver (admissibleDyckShiftRel n hn dir)}
    (e : p ⟶ q) : genToRepObj k hn dir ⟨p⟩ ⟶ genToRepObj k hn dir ⟨q⟩ :=
  eqToHom (genToRepObj_of_peak k hn dir ⟨p⟩ (step_fst_peak e)) ≫
    intervalStdHom k (step_validIntervalHom e) ≫
    eqToHom (genToRepObj_of_peak k hn dir ⟨q⟩ (step_snd_peak e)).symm

private noncomputable def pathToRepHom (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n)
    (dir : Fin (n - 2) → Bool) :
    ∀ {p q : DyckShiftQuiver (admissibleDyckShiftRel n hn dir)},
      Quiver.Path p q → (genToRepObj k hn dir ⟨p⟩ ⟶ genToRepObj k hn dir ⟨q⟩)
  | _, _, .nil => 𝟙 _
  | _, _, .cons γ e => pathToRepHom k hn dir γ ≫ edgeToRepHom k hn dir e

private lemma pathToRepHom_nil (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n)
    (dir : Fin (n - 2) → Bool) (p : DyckShiftQuiver (admissibleDyckShiftRel n hn dir)) :
    pathToRepHom k hn dir
      (@Quiver.Path.nil (DyckShiftQuiver (admissibleDyckShiftRel n hn dir)) _ p) = 𝟙 _ := by
  unfold pathToRepHom; rfl

private lemma pathToRepHom_cons (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n)
    (dir : Fin (n - 2) → Bool) {p q r : DyckShiftQuiver (admissibleDyckShiftRel n hn dir)}
    (γ : Quiver.Path (V := DyckShiftQuiver (admissibleDyckShiftRel n hn dir)) p q)
    (e : @Quiver.Hom (DyckShiftQuiver (admissibleDyckShiftRel n hn dir)) _ q r) :
    pathToRepHom k hn dir (γ.cons e) =
      pathToRepHom k hn dir γ ≫ edgeToRepHom k hn dir e := by
  conv_lhs => unfold pathToRepHom

private lemma pathToRepHom_comp (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n)
    (dir : Fin (n - 2) → Bool) {p q r : DyckShiftQuiver (admissibleDyckShiftRel n hn dir)}
    (γ₁ : Quiver.Path (V := DyckShiftQuiver (admissibleDyckShiftRel n hn dir)) p q)
    (γ₂ : Quiver.Path (V := DyckShiftQuiver (admissibleDyckShiftRel n hn dir)) q r) :
    pathToRepHom k hn dir (γ₁.comp γ₂) = pathToRepHom k hn dir γ₁ ≫ pathToRepHom k hn dir γ₂ := by
  induction γ₂ with
  | nil => simp [pathToRepHom_nil]
  | cons δ e ih => simp only [Quiver.Path.comp_cons, pathToRepHom_cons, ih, Category.assoc]

private noncomputable def freeShiftToRepFunctor (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n)
    (dir : Fin (n - 2) → Bool) :
    FreeShiftPathCat k (admissibleDyckShiftRel n hn dir) ⥤ FinDimPathRep k dir where
  obj p := genToRepObj k hn dir p
  map f := by classical exact f.sum fun γ c ↦ c • pathToRepHom k hn dir γ
  map_id _ := by classical simp [CategoryStruct.id, pathToRepHom_nil]
  map_comp {p q r} f g := by
    classical
    let f' : Quiver.Path p.as q.as →₀ k := f; let g' : Quiver.Path q.as r.as →₀ k := g
    change (freeShiftComp f' g').sum (fun γ c ↦ c • pathToRepHom k hn dir γ) =
      (f'.sum fun γ₁ c₁ ↦ c₁ • pathToRepHom k hn dir γ₁) ≫
        (g'.sum fun γ₂ c₂ ↦ c₂ • pathToRepHom k hn dir γ₂)
    rw [freeShiftComp_def]
    rw [Finsupp.sum_sum_index (by intro; simp) (by intro a c₁ c₂; simp [add_smul]),
      Finsupp.sum, Finsupp.sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun γ₁ _ ↦ ?_
    rw [Finsupp.sum_sum_index (by intro; simp) (by intro a c₁ c₂; simp [add_smul]),
      Finsupp.sum, Finsupp.sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun γ₂ _ ↦ ?_
    rw [Finsupp.sum_single_index (by simp), pathToRepHom_comp, Linear.smul_comp,
      Linear.comp_smul, smul_smul]

private noncomputable instance instAdditiveFreeShiftToRepFunctor (k : Type u) [Field k] {n : ℕ}
    (hn : 2 ≤ n) (dir : Fin (n - 2) → Bool) :
    (freeShiftToRepFunctor k hn dir).Additive where
  map_add {p q} f g := by
    classical
    let f' : Quiver.Path p.as q.as →₀ k := f; let g' : Quiver.Path p.as q.as →₀ k := g
    change ((f' + g').sum fun γ c ↦ c • pathToRepHom k hn dir γ) =
      (f'.sum fun γ c ↦ c • pathToRepHom k hn dir γ) +
        (g'.sum fun γ c ↦ c • pathToRepHom k hn dir γ)
    exact Finsupp.sum_add_index (by intro; simp) (by intro _ _ _; simp [add_smul])

private lemma pathToRepHom_coord {k : Type u} [Field k] {n : ℕ} (hn : 2 ≤ n)
    (dir : Fin (n - 2) → Bool)
    {p q : DyckShiftQuiver (admissibleDyckShiftRel n hn dir)}
    (hp : p.1.peakCount = n - 1) (hq : q.1.peakCount = n - 1)
    (γ : Quiver.Path p q) (v : TauCeti.OrientedPathQuiver (n - 2) dir) :
    let u := peakGenToPair hn p hp
    let w := peakGenToPair hn q hq
    let m : intervalFinDimObj k dir (toPathFin hn u.1.1) (toPathFin hn u.1.2) ⟶
        intervalFinDimObj k dir (toPathFin hn w.1.1) (toPathFin hn w.1.2) :=
      eqToHom (genToRepObj_of_peak k hn dir ⟨p⟩ hp).symm ≫
        pathToRepHom k hn dir γ ≫
        eqToHom (genToRepObj_of_peak k hn dir ⟨q⟩ hq)
    TauCeti.OrientedPathQuiver.intervalRepCoord k dir
        ⟨toPathFin hn w.1.1⟩ ⟨toPathFin hn w.1.2⟩ v
      ((m.hom.app ((Paths.of _).obj v)).hom
        (TauCeti.OrientedPathQuiver.intervalRepGenerator k dir
          ⟨toPathFin hn u.1.1⟩ ⟨toPathFin hn u.1.2⟩ v)) =
      if ⟨v.val.val, by have := v.val.isLt; omega⟩ ∈ pathSuppInter γ then 1 else 0 := by
  induction γ with
  | nil =>
    rw [Subsingleton.elim hq hp]
    dsimp only
    rw [pathToRepHom_nil, pathSuppInter_nil, Category.id_comp, eqToHom_trans, eqToHom_refl]
    change TauCeti.OrientedPathQuiver.intervalRepCoord k dir _ _ v
      (TauCeti.OrientedPathQuiver.intervalRepGenerator k dir _ _ v) = _
    rw [TauCeti.OrientedPathQuiver.intervalRepCoord_generator]
    let vFin : Fin (n - 1) := ⟨v.val.val, by have := v.val.isLt; omega⟩
    have hiff : vFin ∈ dyckSupp n p ↔
        ((⟨toPathFin hn (peakGenToPair hn p hp).1.1⟩ :
            TauCeti.OrientedPathQuiver (n - 2) dir) ≤ v ∧
          v ≤ ⟨toPathFin hn (peakGenToPair hn p hp).1.2⟩) := by
      rw [mem_dyckSupp_of_peak hn p hp vFin]; rfl
    by_cases hv_in : vFin ∈ dyckSupp n p
    · rw [ite_eq_left hv_in, ite_eq_left (hiff.mp hv_in)]
    · rw [ite_eq_right hv_in, ite_eq_right (fun h ↦ hv_in (hiff.mpr h))]
  | @cons b_mid c_end δ e ih =>
    have hr := step_fst_peak e; have hq' := step_snd_peak e
    have hv_step := step_validIntervalHom e; have ih' := ih hr
    rw [Subsingleton.elim hq hq']; dsimp only at ih' ⊢
    rw [pathToRepHom_cons, pathSuppInter_cons]; unfold edgeToRepHom
    set u := peakGenToPair hn p hp; set r := peakGenToPair hn b_mid hr
    set w := peakGenToPair hn c_end hq'
    have hm_eq :
        eqToHom (genToRepObj_of_peak k hn dir ⟨p⟩ hp).symm ≫
          (pathToRepHom k hn dir δ ≫
            (eqToHom (genToRepObj_of_peak k hn dir ⟨b_mid⟩ hr) ≫ intervalStdHom k hv_step ≫
              eqToHom (genToRepObj_of_peak k hn dir ⟨c_end⟩ hq').symm)) ≫
          eqToHom (genToRepObj_of_peak k hn dir ⟨c_end⟩ hq') =
        (eqToHom (genToRepObj_of_peak k hn dir ⟨p⟩ hp).symm ≫
          pathToRepHom k hn dir δ ≫
          eqToHom (genToRepObj_of_peak k hn dir ⟨b_mid⟩ hr)) ≫ intervalStdHom k hv_step := by
      simp [Category.assoc]
    rw [hm_eq]
    set m₀ := eqToHom (genToRepObj_of_peak k hn dir ⟨p⟩ hp).symm ≫
      pathToRepHom k hn dir δ ≫ eqToHom (genToRepObj_of_peak k hn dir ⟨b_mid⟩ hr)
    have hm₀_gen : ((m₀.hom.app ((Paths.of _).obj v)).hom
        (TauCeti.OrientedPathQuiver.intervalRepGenerator k dir
          ⟨toPathFin hn u.1.1⟩ ⟨toPathFin hn u.1.2⟩ v)) =
        (if ⟨v.val.val, by have := v.val.isLt; omega⟩ ∈ pathSuppInter δ then (1 : k) else 0) •
          TauCeti.OrientedPathQuiver.intervalRepGenerator k dir
            ⟨toPathFin hn r.1.1⟩ ⟨toPathFin hn r.1.2⟩ v := by
      rw [← ih', TauCeti.OrientedPathQuiver.intervalRepCoord_smul_intervalRepGenerator]
    change TauCeti.OrientedPathQuiver.intervalRepCoord k dir _ _ v
      (((intervalStdHom k hv_step).hom.app ((Paths.of _).obj v)).hom
        ((m₀.hom.app ((Paths.of _).obj v)).hom _)) = _
    rw [hm₀_gen, map_smul, map_smul, coord_intervalStdHom_generator k hv_step v, smul_eq_mul]
    let vFin : Fin (n - 1) := ⟨v.val.val, by have := v.val.isLt; omega⟩
    have hmem_c := mem_dyckSupp_of_peak hn c_end hq' vFin
    by_cases hδ : vFin ∈ pathSuppInter δ
    · rw [ite_eq_left hδ, one_mul]
      have hrv : (⟨toPathFin hn r.1.1⟩ : TauCeti.OrientedPathQuiver (n - 2) dir) ≤ v ∧
          v ≤ ⟨toPathFin hn r.1.2⟩ :=
        (mem_dyckSupp_of_peak hn b_mid hr vFin).mp (pathSuppInter_subset_right δ hδ)
      by_cases hwv : w.1.1 ≤ vFin ∧ vFin ≤ w.1.2
      · rw [ite_eq_left ⟨hrv, hwv⟩, ite_eq_left (Finset.mem_inter.mpr ⟨hδ, hmem_c.mpr hwv⟩)]
      · rw [ite_eq_right (fun h ↦ hwv h.2),
          ite_eq_right (fun h ↦ hwv (hmem_c.mp (Finset.mem_inter.mp h).2))]
    · rw [ite_eq_right hδ, zero_mul,
        ite_eq_right (fun h ↦ hδ (Finset.mem_inter.mp h).1)]

private lemma intervalFinDimHom_eq_of_coord {k : Type u} [Field k] {N : ℕ}
    {dir : Fin N → Bool} {a b c d : Fin (N + 1)}
    (f g : intervalFinDimObj k dir a b ⟶ intervalFinDimObj k dir c d)
    (h : ∀ v : TauCeti.OrientedPathQuiver N dir,
      TauCeti.OrientedPathQuiver.intervalRepCoord k dir ⟨c⟩ ⟨d⟩ v
        ((f.hom.app ((Paths.of _).obj v)).hom
          (TauCeti.OrientedPathQuiver.intervalRepGenerator k dir ⟨a⟩ ⟨b⟩ v)) =
      TauCeti.OrientedPathQuiver.intervalRepCoord k dir ⟨c⟩ ⟨d⟩ v
        ((g.hom.app ((Paths.of _).obj v)).hom
          (TauCeti.OrientedPathQuiver.intervalRepGenerator k dir ⟨a⟩ ⟨b⟩ v))) :
    f = g := by
  apply ObjectProperty.hom_ext; apply NatTrans.ext; funext w
  let v : TauCeti.OrientedPathQuiver N dir := w
  change f.hom.app ((Paths.of _).obj v) = g.hom.app ((Paths.of _).obj v)
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  have hx := TauCeti.OrientedPathQuiver.intervalRepCoord_smul_intervalRepGenerator
    k dir ⟨a⟩ ⟨b⟩ v x
  let gen := TauCeti.OrientedPathQuiver.intervalRepGenerator k dir ⟨a⟩ ⟨b⟩ v
  let cX := TauCeti.OrientedPathQuiver.intervalRepCoord k dir ⟨a⟩ ⟨b⟩ v x
  calc (f.hom.app ((Paths.of _).obj v)).hom x
      = (f.hom.app ((Paths.of _).obj v)).hom (cX • gen) := congrArg _ hx.symm
    _ = cX • (f.hom.app ((Paths.of _).obj v)).hom gen :=
        (f.hom.app ((Paths.of _).obj v)).hom.map_smul cX gen
    _ = cX • (g.hom.app ((Paths.of _).obj v)).hom gen :=
        congrArg (cX • ·) (intervalObj_ext (h v))
    _ = (g.hom.app ((Paths.of _).obj v)).hom (cX • gen) :=
        ((g.hom.app ((Paths.of _).obj v)).hom.map_smul cX gen).symm
    _ = (g.hom.app ((Paths.of _).obj v)).hom x := congrArg _ hx

private lemma pathToRepHom_eq_of_pathSuppInter_eq {k : Type u} [Field k] {n : ℕ} (hn : 2 ≤ n)
    (dir : Fin (n - 2) → Bool)
    {p q : DyckShiftQuiver (admissibleDyckShiftRel n hn dir)}
    (hp : p.1.peakCount = n - 1) (hq : q.1.peakCount = n - 1)
    (γ₁ γ₂ : Quiver.Path p q) (hsupp : pathSuppInter γ₁ = pathSuppInter γ₂) :
    pathToRepHom k hn dir γ₁ = pathToRepHom k hn dir γ₂ := by
  let h1 := genToRepObj_of_peak k hn dir ⟨p⟩ hp; let h2 := genToRepObj_of_peak k hn dir ⟨q⟩ hq
  suffices h : eqToHom h1.symm ≫ pathToRepHom k hn dir γ₁ ≫ eqToHom h2 =
      eqToHom h1.symm ≫ pathToRepHom k hn dir γ₂ ≫ eqToHom h2 by
    simpa [Category.assoc] using congrArg (fun m ↦ eqToHom h1 ≫ m ≫ eqToHom h2.symm) h
  refine intervalFinDimHom_eq_of_coord _ _ fun v ↦ ?_
  rw [pathToRepHom_coord hn dir hp hq γ₁ v, pathToRepHom_coord hn dir hp hq γ₂ v, hsupp]

private lemma pathToRepHom_eq_zero_of_pathSuppInter_empty {k : Type u} [Field k] {n : ℕ}
    (hn : 2 ≤ n) (dir : Fin (n - 2) → Bool)
    {p q : DyckShiftQuiver (admissibleDyckShiftRel n hn dir)}
    (γ : Quiver.Path p q) (hempty : pathSuppInter γ = ∅) :
    pathToRepHom k hn dir γ = 0 := by
  by_cases hp : p.1.peakCount = n - 1
  · by_cases hq : q.1.peakCount = n - 1
    · let h1 := genToRepObj_of_peak k hn dir ⟨p⟩ hp
      let h2 := genToRepObj_of_peak k hn dir ⟨q⟩ hq
      suffices h : eqToHom h1.symm ≫ pathToRepHom k hn dir γ ≫ eqToHom h2 = 0 by
        simpa [Category.assoc] using congrArg (fun m ↦ eqToHom h1 ≫ m ≫ eqToHom h2.symm) h
      let zHom : intervalFinDimObj k dir
          (toPathFin hn (peakGenToPair hn p hp).1.1)
          (toPathFin hn (peakGenToPair hn p hp).1.2) ⟶
        intervalFinDimObj k dir
          (toPathFin hn (peakGenToPair hn q hq).1.1)
          (toPathFin hn (peakGenToPair hn q hq).1.2) := 0
      refine intervalFinDimHom_eq_of_coord _ zHom fun v ↦ ?_
      have hz0 : ((zHom.hom.app ((Paths.of _).obj v)).hom
          (TauCeti.OrientedPathQuiver.intervalRepGenerator k dir
            ⟨toPathFin hn (peakGenToPair hn p hp).1.1⟩
            ⟨toPathFin hn (peakGenToPair hn p hp).1.2⟩ v)) = 0 := rfl
      rw [hz0, map_zero, pathToRepHom_coord hn dir hp hq γ v, hempty]; simp
    · have hq0 : genToRepObj k hn dir ⟨q⟩ = 0 := by
        classical unfold genToRepObj; exact dite_eq_right hq
      exact (hq0 ▸ Limits.isZero_zero _).eq_of_tgt _ _
  · have hp0 : genToRepObj k hn dir ⟨p⟩ = 0 := by
      classical unfold genToRepObj; exact dite_eq_right hp
    exact (hp0 ▸ Limits.isZero_zero _).eq_of_src _ _

private lemma fin_eq_of_leftRank {n : ℕ} (hn : 2 ≤ n) (dir : Fin (n - 2) → Bool)
    {x y : Fin (n - 1)}
    (h : (leftRankEquiv dir (toPathFin hn x)).val = (leftRankEquiv dir (toPathFin hn y)).val) :
    x = y :=
  Fin.ext (congrArg (Fin.val (n := (n - 2) + 1)) ((leftRankEquiv dir).injective (Fin.ext h)))

private lemma fin_eq_of_rightRank {n : ℕ} (hn : 2 ≤ n) (dir : Fin (n - 2) → Bool)
    {x y : Fin (n - 1)}
    (h : (rightRankEquiv dir (toPathFin hn x)).val = (rightRankEquiv dir (toPathFin hn y)).val) :
    x = y :=
  Fin.ext (congrArg (Fin.val (n := (n - 2) + 1)) ((rightRankEquiv dir).injective (Fin.ext h)))

private lemma diamond_interval_inter_eq {X : Type*} (P : X → X → Prop)
    (fL fR : X → ℕ) (hfL : Function.Injective fL) (hfR : Function.Injective fR)
    (u m1 m2 v : X × X) (hm_ne : m1 ≠ m2)
    (hs1 : (fL m1.1 = fL u.1 + 1 ∧ m1.2 = u.2) ∨ (m1.1 = u.1 ∧ fR m1.2 = fR u.2 + 1))
    (hs2 : (fL v.1 = fL m1.1 + 1 ∧ v.2 = m1.2) ∨ (v.1 = m1.1 ∧ fR v.2 = fR m1.2 + 1))
    (hs1' : (fL m2.1 = fL u.1 + 1 ∧ m2.2 = u.2) ∨ (m2.1 = u.1 ∧ fR m2.2 = fR u.2 + 1))
    (hs2' : (fL v.1 = fL m2.1 + 1 ∧ v.2 = m2.2) ∨ (v.1 = m2.1 ∧ fR v.2 = fR m2.2 + 1))
    (x : X) :
    ((P u.1 x ∧ P x u.2) ∧ P m1.1 x ∧ P x m1.2) ∧ P v.1 x ∧ P x v.2 ↔
      ((P u.1 x ∧ P x u.2) ∧ P m2.1 x ∧ P x m2.2) ∧ P v.1 x ∧ P x v.2 := by
  have hmid : (m1.1 = v.1 ∧ m1.2 = u.2 ∧ m2.1 = u.1 ∧ m2.2 = v.2) ∨
      (m1.1 = u.1 ∧ m1.2 = v.2 ∧ m2.1 = v.1 ∧ m2.2 = u.2) := by
    rcases hs1 with ⟨l1, r1⟩ | ⟨l1, r1⟩
    · rcases hs2 with ⟨l2, r2⟩ | ⟨l2, r2⟩
      · exfalso
        have hv2 : fR v.2 = fR u.2 := by rw [r2, r1]
        rcases hs1' with ⟨l1', r1'⟩ | ⟨_, r1'⟩
        · exact hm_ne (Prod.ext (hfL (l1.trans l1'.symm)) (r1.trans r1'.symm))
        · rcases hs2' with ⟨_, r2'⟩ | ⟨_, r2'⟩ <;> [rw [r2'] at hv2; skip] <;> omega
      · rcases hs1' with ⟨l1', r1'⟩ | ⟨l1', r1'⟩
        · exact absurd (Prod.ext (hfL (l1.trans l1'.symm)) (r1.trans r1'.symm)) hm_ne
        · rcases hs2' with ⟨_, r2'⟩ | ⟨l2', _⟩
          · exact Or.inl ⟨l2.symm, r1, l1', r2'.symm⟩
          · exfalso; have : m2.1 = m1.1 := l2'.symm.trans l2
            have : fL m2.1 = fL u.1 := by rw [l1']
            have : fL m2.1 = fL m1.1 := congrArg fL ‹m2.1 = m1.1›; omega
    · rcases hs2 with ⟨l2, r2⟩ | ⟨l2, r2⟩
      · rcases hs1' with ⟨l1', r1'⟩ | ⟨l1', r1'⟩
        · rcases hs2' with ⟨_, r2'⟩ | ⟨l2', _⟩
          · exfalso; have : m2.2 = m1.2 := r2'.symm.trans r2
            have : fR m2.2 = fR u.2 := by rw [r1']
            have : fR m2.2 = fR m1.2 := congrArg fR ‹m2.2 = m1.2›; omega
          · exact Or.inr ⟨l1, r2.symm, l2'.symm, r1'⟩
        · exact absurd (Prod.ext (l1.trans l1'.symm) (hfR (r1.trans r1'.symm))) hm_ne
      · exfalso
        have hv1 : fL v.1 = fL u.1 := by rw [l2, l1]
        rcases hs1' with ⟨l1', _⟩ | ⟨l1', r1'⟩
        · rcases hs2' with ⟨l2', _⟩ | ⟨l2', _⟩ <;> [skip; rw [l2'] at hv1] <;> omega
        · exact hm_ne (Prod.ext (l1.trans l1'.symm) (hfR (r1.trans r1'.symm)))
  rcases hmid with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · rw [h1, h2, h3, h4]
    exact ⟨fun ⟨⟨⟨a, b⟩, _, _⟩, c, d⟩ ↦ ⟨⟨⟨a, b⟩, a, d⟩, c, d⟩,
      fun ⟨⟨⟨a, b⟩, _, _⟩, c, d⟩ ↦ ⟨⟨⟨a, b⟩, c, b⟩, c, d⟩⟩
  · rw [h1, h2, h3, h4]
    exact ⟨fun ⟨⟨⟨a, b⟩, _, _⟩, c, d⟩ ↦ ⟨⟨⟨a, b⟩, c, b⟩, c, d⟩,
      fun ⟨⟨⟨a, b⟩, _, _⟩, c, d⟩ ↦ ⟨⟨⟨a, b⟩, a, d⟩, c, d⟩⟩

private lemma diamond_pathSuppInter_eq {n : ℕ} (hn : 2 ≤ n) (dir : Fin (n - 2) → Bool)
    {p w₁ w₂ q : DyckPathGen n} (hne : w₁ ≠ w₂)
    (F : (admissibleDyckShiftRel n hn dir).allow p w₁)
    (G : (admissibleDyckShiftRel n hn dir).allow w₁ q)
    (F' : (admissibleDyckShiftRel n hn dir).allow p w₂)
    (G' : (admissibleDyckShiftRel n hn dir).allow w₂ q) :
    pathSuppInter ((Quiver.Hom.toPath (V := DyckShiftQuiver (admissibleDyckShiftRel n hn dir))
        F).comp (Quiver.Hom.toPath G)) =
      pathSuppInter ((Quiver.Hom.toPath (V := DyckShiftQuiver (admissibleDyckShiftRel n hn dir))
        F').comp (Quiver.Hom.toPath G')) := by
  have hcomp_supp {w : DyckPathGen n} (e₁ : (admissibleDyckShiftRel n hn dir).allow p w)
      (e₂ : (admissibleDyckShiftRel n hn dir).allow w q) :
      pathSuppInter ((Quiver.Hom.toPath
          (V := DyckShiftQuiver (admissibleDyckShiftRel n hn dir)) e₁).comp
        (Quiver.Hom.toPath e₂)) = dyckSupp n p ∩ dyckSupp n w ∩ dyckSupp n q := by
    change pathSuppInter ((Quiver.Path.nil.cons e₁).cons e₂) = _; simp [Finset.inter_assoc]
  rw [hcomp_supp F G, hcomp_supp F' G']
  obtain ⟨⟨hp, hw1, hs1⟩⟩ := F; obtain ⟨⟨hw1_g, hq, hs2⟩⟩ := G
  obtain ⟨⟨hp_f, hw2, hs1'⟩⟩ := F'; obtain ⟨⟨hw2_g, hq_g, hs2'⟩⟩ := G'
  cases Subsingleton.elim hw1_g hw1; cases Subsingleton.elim hp_f hp
  cases Subsingleton.elim hw2_g hw2; cases Subsingleton.elim hq_g hq
  have hm_ne : (peakGenToPair hn w₁ hw1).1 ≠ (peakGenToPair hn w₂ hw2).1 := fun h ↦ hne (by
    rw [← pairToPeakGen_peakGenToPair hn w₁ hw1, ← pairToPeakGen_peakGenToPair hn w₂ hw2,
      Subtype.ext h])
  ext x
  simp only [Finset.mem_inter, mem_dyckSupp_of_peak hn p hp, mem_dyckSupp_of_peak hn w₁ hw1,
    mem_dyckSupp_of_peak hn w₂ hw2, mem_dyckSupp_of_peak hn q hq]
  exact diamond_interval_inter_eq (· ≤ ·)
    (fun z : Fin (n - 1) ↦ (leftRankEquiv dir (toPathFin hn z)).val)
    (fun z : Fin (n - 1) ↦ (rightRankEquiv dir (toPathFin hn z)).val)
    (fun _ _ h ↦ fin_eq_of_leftRank hn dir h) (fun _ _ h ↦ fin_eq_of_rightRank hn dir h)
    (peakGenToPair hn p hp).1 (peakGenToPair hn w₁ hw1).1
    (peakGenToPair hn w₂ hw2).1 (peakGenToPair hn q hq).1 hm_ne hs1 hs2 hs1' hs2' x

private lemma dyckBaseIdeal_le_kerIdeal (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n)
    (dir : Fin (n - 2) → Bool) :
    dyckBaseIdeal k (admissibleDyckShiftRel n hn dir) ≤
      (freeShiftToRepFunctor k hn dir).kerIdeal := by
  rw [dyckBaseIdeal_def, TauCeti.MorphismIdeal.span_le_iff]
  intro p q h hh; rw [SetLike.mem_coe, Functor.mem_kerIdeal_hom]
  rcases hh with ⟨w₁, w₂, hne, F, G, F', G', rfl⟩ | ⟨γ, hempty, rfl⟩
  · rw [Functor.map_sub, sub_eq_zero]; classical
    change (Finsupp.single _ (1 : k)).sum (fun γ c ↦ c • pathToRepHom k hn dir γ) =
      (Finsupp.single _ (1 : k)).sum (fun γ c ↦ c • pathToRepHom k hn dir γ)
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), one_smul, one_smul]
    exact pathToRepHom_eq_of_pathSuppInter_eq hn dir (step_fst_peak F) (step_snd_peak G) _ _
      (diamond_pathSuppInter_eq hn dir hne F G F' G')
  · classical
    change (Finsupp.single γ (1 : k)).sum (fun γ' c ↦ c • pathToRepHom k hn dir γ') = 0
    rw [Finsupp.sum_single_index (by simp), one_smul]
    exact pathToRepHom_eq_zero_of_pathSuppInter_empty hn dir γ hempty

private lemma path_ranks_monotone {n : ℕ} {hn : 2 ≤ n} {dir : Fin (n - 2) → Bool}
    {p q : DyckShiftQuiver (admissibleDyckShiftRel n hn dir)}
    (hp : p.1.peakCount = n - 1) (γ : Quiver.Path p q) :
    ∃ hq : q.1.peakCount = n - 1,
      let u := peakGenToPair hn p hp; let v := peakGenToPair hn q hq
      leftRankEquiv dir (toPathFin hn u.1.1) ≤ leftRankEquiv dir (toPathFin hn v.1.1) ∧
        rightRankEquiv dir (toPathFin hn u.1.2) ≤ rightRankEquiv dir (toPathFin hn v.1.2) := by
  induction γ with
  | nil => exact ⟨hp, le_rfl, le_rfl⟩
  | cons δ e ih =>
    obtain ⟨hr, ihr1, ihr2⟩ := ih; obtain ⟨⟨hr', hq, hstep⟩⟩ := e
    cases Subsingleton.elim hr' hr
    rcases hstep with ⟨hl, hdb⟩ | ⟨hca, hr_step⟩
    · exact ⟨hq, ihr1.trans (Fin.le_def.mpr (by omega)), by simpa [hdb] using ihr2⟩
    · exact ⟨hq, by simpa [hca] using ihr1, ihr2.trans (Fin.le_def.mpr (by omega))⟩

private noncomputable def gridPeakGen {n : ℕ} (hn : 2 ≤ n) (dir : Fin (n - 2) → Bool)
    (i j : Fin ((n - 2) + 1))
    (hij : ((leftRankEquiv dir).symm i).val ≤ ((rightRankEquiv dir).symm j).val) :
    DyckPathGen n :=
  pairToPeakGen hn ⟨(ofPathFin hn ((leftRankEquiv dir).symm i),
    ofPathFin hn ((rightRankEquiv dir).symm j)), hij⟩

private lemma gridPeakGen_pair {n : ℕ} (hn : 2 ≤ n) (dir : Fin (n - 2) → Bool)
    (i j : Fin ((n - 2) + 1))
    (hij : ((leftRankEquiv dir).symm i).val ≤ ((rightRankEquiv dir).symm j).val) :
    let p := gridPeakGen hn dir i j hij
    ∃ hp : p.1.peakCount = n - 1,
      leftRankEquiv dir (toPathFin hn (peakGenToPair hn p hp).1.1) = i ∧
      rightRankEquiv dir (toPathFin hn (peakGenToPair hn p hp).1.2) = j ∧
      (peakGenToPair hn p hp).1 = (ofPathFin hn ((leftRankEquiv dir).symm i),
        ofPathFin hn ((rightRankEquiv dir).symm j)) := by
  dsimp only [gridPeakGen]
  let x : { x : Fin (n - 1) × Fin (n - 1) // x.1 ≤ x.2 } :=
    ⟨(ofPathFin hn ((leftRankEquiv dir).symm i), ofPathFin hn ((rightRankEquiv dir).symm j)), hij⟩
  refine ⟨peakCount_pairToPeakGen hn x, ?_, ?_, by rw [peakGenToPair_pairToPeakGen hn x]⟩
  · rw [peakGenToPair_pairToPeakGen hn x]; exact (leftRankEquiv dir).apply_symm_apply i
  · rw [peakGenToPair_pairToPeakGen hn x]; exact (rightRankEquiv dir).apply_symm_apply j

private noncomputable def gridHorizEdge {n : ℕ} (hn : 2 ≤ n) (dir : Fin (n - 2) → Bool)
    {i i' j : Fin ((n - 2) + 1)} (hi : i'.val = i.val + 1)
    (h1 : ((leftRankEquiv dir).symm i).val ≤ ((rightRankEquiv dir).symm j).val)
    (h2 : ((leftRankEquiv dir).symm i').val ≤ ((rightRankEquiv dir).symm j).val) :
    @Quiver.Hom (DyckShiftQuiver (admissibleDyckShiftRel n hn dir)) _
      (gridPeakGen hn dir i j h1) (gridPeakGen hn dir i' j h2) := by
  refine ⟨?_⟩
  obtain ⟨hp1, hl1, _, hp1_eq⟩ := gridPeakGen_pair hn dir i j h1
  obtain ⟨hp2, hl2, _, hp2_eq⟩ := gridPeakGen_pair hn dir i' j h2
  exact ⟨hp1, hp2, Or.inl ⟨by rw [hl1, hl2, hi],
    by rw [congrArg Prod.snd hp1_eq, congrArg Prod.snd hp2_eq]⟩⟩

private noncomputable def gridVertEdge {n : ℕ} (hn : 2 ≤ n) (dir : Fin (n - 2) → Bool)
    {i j j' : Fin ((n - 2) + 1)} (hj : j'.val = j.val + 1)
    (h1 : ((leftRankEquiv dir).symm i).val ≤ ((rightRankEquiv dir).symm j).val)
    (h2 : ((leftRankEquiv dir).symm i).val ≤ ((rightRankEquiv dir).symm j').val) :
    @Quiver.Hom (DyckShiftQuiver (admissibleDyckShiftRel n hn dir)) _
      (gridPeakGen hn dir i j h1) (gridPeakGen hn dir i j' h2) := by
  refine ⟨?_⟩
  obtain ⟨hp1, _, hr1, hp1_eq⟩ := gridPeakGen_pair hn dir i j h1
  obtain ⟨hp2, _, hr2, hp2_eq⟩ := gridPeakGen_pair hn dir i j' h2
  exact ⟨hp1, hp2, Or.inr ⟨by rw [congrArg Prod.fst hp1_eq, congrArg Prod.fst hp2_eq],
    by rw [hr1, hr2, hj]⟩⟩

private lemma rect_valid {n : ℕ} (_hn : 2 ≤ n) (dir : Fin (n - 2) → Bool)
    {a b c d : Fin ((n - 2) + 1)} (hab : a ≤ b) (hcd : c ≤ d)
    (hv : ValidIntervalHom dir a b c d)
    {i j : Fin ((n - 2) + 1)}
    (hi1 : leftRankEquiv dir a ≤ i) (hi2 : i ≤ leftRankEquiv dir c)
    (hj1 : rightRankEquiv dir b ≤ j) (hj2 : j ≤ rightRankEquiv dir d) :
    ((leftRankEquiv dir).symm i).val ≤ max a.val c.val ∧
      min b.val d.val ≤ ((rightRankEquiv dir).symm j).val ∧
      ((leftRankEquiv dir).symm i).val ≤ ((rightRankEquiv dir).symm j).val := by
  have hau : a = (leftRankEquiv dir).symm i ∨ leftEndpointLt dir a ((leftRankEquiv dir).symm i) :=
    (leftRankEquiv_le_iff dir a _).mp (by simpa using hi1)
  have huc : (leftRankEquiv dir).symm i = c ∨ leftEndpointLt dir ((leftRankEquiv dir).symm i) c :=
    (leftRankEquiv_le_iff dir _ c).mp (by simpa using hi2)
  have hbv : b = (rightRankEquiv dir).symm j ∨
      rightEndpointLt dir b ((rightRankEquiv dir).symm j) :=
    (rightRankEquiv_le_iff dir b _).mp (by simpa using hj1)
  have hvd : (rightRankEquiv dir).symm j = d ∨
      rightEndpointLt dir ((rightRankEquiv dir).symm j) d :=
    (rightRankEquiv_le_iff dir _ d).mp (by simpa using hj2)
  have hl := le_max_of_leftEndpointLe dir hau huc
  have hr := min_le_of_rightEndpointLe dir hbv hvd
  have hmid : max a.val c.val ≤ min b.val d.val :=
    max_le (le_min hab hv.1) (le_min hv.2.1 hcd)
  exact ⟨hl, hr, hl.trans (hmid.trans hr)⟩

private noncomputable def rectHorizPath {n : ℕ} (hn : 2 ≤ n) (dir : Fin (n - 2) → Bool)
    {a b c d : Fin ((n - 2) + 1)} (hab : a ≤ b) (hcd : c ≤ d)
    (hv : ValidIntervalHom dir a b c d)
    (j : Fin ((n - 2) + 1)) (hj1 : rightRankEquiv dir b ≤ j) (hj2 : j ≤ rightRankEquiv dir d) :
    ∀ (s : ℕ) (hs : (leftRankEquiv dir a).val + s ≤ (leftRankEquiv dir c).val),
      Quiver.Path (V := DyckShiftQuiver (admissibleDyckShiftRel n hn dir))
        (gridPeakGen hn dir (leftRankEquiv dir a) j
          (rect_valid hn dir hab hcd hv le_rfl
            ((leftRankEquiv_le_iff dir a c).mpr hv.2.2.1) hj1 hj2).2.2)
        (gridPeakGen hn dir ⟨(leftRankEquiv dir a).val + s,
            by have := (leftRankEquiv dir c).isLt; omega⟩ j
          (rect_valid hn dir hab hcd hv (Fin.le_def.mpr (by dsimp; omega))
            (Fin.le_def.mpr hs) hj1 hj2).2.2)
  | 0, _ => Quiver.Path.nil
  | s + 1, hs =>
    (rectHorizPath hn dir hab hcd hv j hj1 hj2 s (by omega)).cons
      (gridHorizEdge hn dir (by simp; omega) _ _)

private noncomputable def rectVertPath {n : ℕ} (hn : 2 ≤ n) (dir : Fin (n - 2) → Bool)
    {a b c d : Fin ((n - 2) + 1)} (hab : a ≤ b) (hcd : c ≤ d)
    (hv : ValidIntervalHom dir a b c d)
    (i : Fin ((n - 2) + 1)) (hi1 : leftRankEquiv dir a ≤ i) (hi2 : i ≤ leftRankEquiv dir c) :
    ∀ (t : ℕ) (ht : (rightRankEquiv dir b).val + t ≤ (rightRankEquiv dir d).val),
      Quiver.Path (V := DyckShiftQuiver (admissibleDyckShiftRel n hn dir))
        (gridPeakGen hn dir i (rightRankEquiv dir b)
          (rect_valid hn dir hab hcd hv hi1 hi2 le_rfl
            ((rightRankEquiv_le_iff dir b d).mpr hv.2.2.2)).2.2)
        (gridPeakGen hn dir i ⟨(rightRankEquiv dir b).val + t,
            by have := (rightRankEquiv dir d).isLt; omega⟩
          (rect_valid hn dir hab hcd hv hi1 hi2 (Fin.le_def.mpr (by dsimp; omega))
            (Fin.le_def.mpr ht)).2.2)
  | 0, _ => Quiver.Path.nil
  | t + 1, ht =>
    (rectVertPath hn dir hab hcd hv i hi1 hi2 t (by omega)).cons
      (gridVertEdge hn dir (by simp; omega) _ _)

private noncomputable abbrev singleHom (k : Type u) [Field k] {n : ℕ} {R : DyckShiftRel n}
    {p q : DyckShiftQuiver R} (γ : Quiver.Path (V := DyckShiftQuiver R) p q) (c : k) :
    ((⟨p⟩ : FreeShiftPathCat k R) ⟶ (⟨q⟩ : FreeShiftPathCat k R)) :=
  Finsupp.single γ c

private lemma single_comp_eq {k : Type u} [Field k] {n : ℕ} {R : DyckShiftRel n}
    {p q r : DyckShiftQuiver R}
    (γ₁ : Quiver.Path (V := DyckShiftQuiver R) p q)
    (γ₂ : Quiver.Path (V := DyckShiftQuiver R) q r) :
    singleHom k γ₁ 1 ≫ singleHom k γ₂ 1 =
      singleHom k (@Quiver.Path.comp (DyckShiftQuiver R) _ _ _ _ γ₁ γ₂) 1 := by
  classical
  change freeShiftComp (Finsupp.single γ₁ (1 : k)) (Finsupp.single γ₂ (1 : k)) =
    Finsupp.single (@Quiver.Path.comp (DyckShiftQuiver R) _ _ _ _ γ₁ γ₂) (1 : k)
  rw [freeShiftComp_def]
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), one_mul]

private lemma idealRel_refl {C : Type*} [Category* C] [Preadditive C]
    (I : TauCeti.MorphismIdeal C) {X Y : C} (f : X ⟶ Y) : I.rel f f := by
  rw [TauCeti.MorphismIdeal.rel_iff, sub_self]
  exact zero_mem _

private lemma idealRel_trans {C : Type*} [Category* C] [Preadditive C]
    (I : TauCeti.MorphismIdeal C) {X Y : C} {f g h : X ⟶ Y}
    (h1 : I.rel f g) (h2 : I.rel g h) : I.rel f h := by
  rw [TauCeti.MorphismIdeal.rel_iff] at h1 h2 ⊢
  rw [← sub_add_sub_cancel f g h]
  exact add_mem h1 h2

private lemma idealRel_comp_left {C : Type*} [Category* C] [Preadditive C]
    (I : TauCeti.MorphismIdeal C) {X Y Z : C} (f : X ⟶ Y) {g₁ g₂ : Y ⟶ Z}
    (h : I.rel g₁ g₂) : I.rel (f ≫ g₁) (f ≫ g₂) := by
  rw [TauCeti.MorphismIdeal.rel_iff] at h ⊢
  rw [← Preadditive.comp_sub]
  exact I.comp_mem_left f h

private lemma idealRel_comp_right {C : Type*} [Category* C] [Preadditive C]
    (I : TauCeti.MorphismIdeal C) {X Y Z : C} {f₁ f₂ : X ⟶ Y} (g : Y ⟶ Z)
    (h : I.rel f₁ f₂) : I.rel (f₁ ≫ g) (f₂ ≫ g) := by
  rw [TauCeti.MorphismIdeal.rel_iff] at h ⊢
  rw [← Preadditive.sub_comp]
  exact I.comp_mem_right g h

private lemma vertPath_comp_horizEdge_rel (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n)
    (dir : Fin (n - 2) → Bool)
    {a b c d : Fin ((n - 2) + 1)} (hab : a ≤ b) (hcd : c ≤ d)
    (hv : ValidIntervalHom dir a b c d)
    {i i' : Fin ((n - 2) + 1)} (hii' : i'.val = i.val + 1)
    (hi1 : leftRankEquiv dir a ≤ i) (hi2 : i' ≤ leftRankEquiv dir c) :
    ∀ (t : ℕ) (ht : (rightRankEquiv dir b).val + t ≤ (rightRankEquiv dir d).val),
      let R := admissibleDyckShiftRel n hn dir
      let hi_c : i ≤ leftRankEquiv dir c := (Fin.le_def.mpr (by omega)).trans hi2
      let hi'_a : leftRankEquiv dir a ≤ i' := hi1.trans (Fin.le_def.mpr (by omega))
      let p₀₀ : FreeShiftPathCat k R := ⟨gridPeakGen hn dir i (rightRankEquiv dir b)
        (rect_valid hn dir hab hcd hv hi1 hi_c le_rfl
          ((rightRankEquiv_le_iff dir b d).mpr hv.2.2.2)).2.2⟩
      let p₁t : FreeShiftPathCat k R := ⟨gridPeakGen hn dir i' ⟨(rightRankEquiv dir b).val + t,
          by have := (rightRankEquiv dir d).isLt; omega⟩
        (rect_valid hn dir hab hcd hv hi'_a hi2 (Fin.le_def.mpr (by dsimp; omega))
          (Fin.le_def.mpr ht)).2.2⟩
      (dyckBaseIdeal k R).rel
        (Finsupp.single ((rectVertPath hn dir hab hcd hv i hi1 hi_c t ht).cons
            (gridHorizEdge hn dir hii' _ _)) (1 : k) : p₀₀ ⟶ p₁t)
        (Finsupp.single ((Quiver.Hom.toPath (V := DyckShiftQuiver R)
            (gridHorizEdge hn dir hii' _ _)).comp
          (rectVertPath hn dir hab hcd hv i' hi'_a hi2 t ht)) (1 : k) : p₀₀ ⟶ p₁t)
  | 0, _ => by
    dsimp only [rectVertPath, Quiver.Path.comp_nil]
    exact idealRel_refl _ _
  | t + 1, ht => by
    let R := admissibleDyckShiftRel n hn dir
    let hi_c : i ≤ leftRankEquiv dir c := (Fin.le_def.mpr (by omega)).trans hi2
    let hi'_a : leftRankEquiv dir a ≤ i' := hi1.trans (Fin.le_def.mpr (by omega))
    have ih := vertPath_comp_horizEdge_rel k hn dir hab hcd hv hii' hi1 hi2 t (by omega)
    let j_t : Fin ((n - 2) + 1) :=
      ⟨(rightRankEquiv dir b).val + t, by have := (rightRankEquiv dir d).isLt; omega⟩
    let j_s : Fin ((n - 2) + 1) :=
      ⟨(rightRankEquiv dir b).val + (t + 1), by have := (rightRankEquiv dir d).isLt; omega⟩
    have hjt_lo : rightRankEquiv dir b ≤ j_t := Fin.le_def.mpr (Nat.le_add_right _ _)
    have hjt_hi : j_t ≤ rightRankEquiv dir d := Fin.le_def.mpr (by change _ + t ≤ _; omega)
    have hjs_lo : rightRankEquiv dir b ≤ j_s := Fin.le_def.mpr (Nat.le_add_right _ _)
    have hjs_hi : j_s ≤ rightRankEquiv dir d := Fin.le_def.mpr ht
    let hj_eq : j_s.val = j_t.val + 1 := by change _ + (t + 1) = _ + t + 1; omega
    let vL := gridVertEdge hn dir hj_eq
      (rect_valid hn dir hab hcd hv hi1 hi_c hjt_lo hjt_hi).2.2
      (rect_valid hn dir hab hcd hv hi1 hi_c hjs_lo hjs_hi).2.2
    let vR := gridVertEdge hn dir hj_eq
      (rect_valid hn dir hab hcd hv hi'_a hi2 hjt_lo hjt_hi).2.2
      (rect_valid hn dir hab hcd hv hi'_a hi2 hjs_lo hjs_hi).2.2
    let hB := gridHorizEdge hn dir hii'
      (rect_valid hn dir hab hcd hv hi1 hi_c hjt_lo hjt_hi).2.2
      (rect_valid hn dir hab hcd hv hi'_a hi2 hjt_lo hjt_hi).2.2
    let hT := gridHorizEdge hn dir hii'
      (rect_valid hn dir hab hcd hv hi1 hi_c hjs_lo hjs_hi).2.2
      (rect_valid hn dir hab hcd hv hi'_a hi2 hjs_lo hjs_hi).2.2
    have hsq : (dyckBaseIdeal k R).rel
        (singleHom k ((Quiver.Hom.toPath (V := DyckShiftQuiver R) vL).comp
            (Quiver.Hom.toPath hT)) 1)
        (singleHom k ((Quiver.Hom.toPath (V := DyckShiftQuiver R) hB).comp
            (Quiver.Hom.toPath vR)) 1) := by
      rw [TauCeti.MorphismIdeal.rel_iff]
      refine TauCeti.MorphismIdeal.subset_span _ _ (Or.inl ⟨_, _, ?_, vL, hT, hB, vR, rfl⟩)
      intro hmid_eq
      obtain ⟨hpL, hlL, _, _⟩ := gridPeakGen_pair hn dir i j_s
        (rect_valid hn dir hab hcd hv hi1 hi_c hjs_lo hjs_hi).2.2
      obtain ⟨hpR, hlR, _, _⟩ := gridPeakGen_pair hn dir i' j_t
        (rect_valid hn dir hab hcd hv hi'_a hi2 hjt_lo hjt_hi).2.2
      have hpair : peakGenToPair hn _ hpL = peakGenToPair hn _ hpR := by
        have aux : ∀ {g₁ g₂ : DyckPathGen n} (h : g₁ = g₂) (h₁ : g₁.1.peakCount = n - 1)
            (h₂ : g₂.1.peakCount = n - 1), peakGenToPair hn g₁ h₁ = peakGenToPair hn g₂ h₂ := by
          intro _ _ h _ _; subst h; rfl
        exact aux hmid_eq hpL hpR
      have : i = i' := by rw [← hlL, ← hlR, hpair]
      have : i.val = i'.val := congrArg Fin.val this; omega
    let γ₀ := rectVertPath hn dir hab hcd hv i hi1 hi_c t (by omega)
    have h1 := idealRel_comp_left (dyckBaseIdeal k R) (singleHom k γ₀ 1) hsq
    rw [single_comp_eq, single_comp_eq] at h1
    have h2 := idealRel_comp_right (dyckBaseIdeal k R)
      (singleHom k (Quiver.Hom.toPath (V := DyckShiftQuiver R) vR) 1) ih
    rw [single_comp_eq, single_comp_eq] at h2
    exact idealRel_trans (dyckBaseIdeal k R) h1 h2

private def castShiftPath {n : ℕ} {R : DyckShiftRel n}
    {a a' b b' : DyckShiftQuiver R} (ha : a = a') (hb : b = b')
    (γ : Quiver.Path (V := DyckShiftQuiver R) a b) :
    Quiver.Path (V := DyckShiftQuiver R) a' b' :=
  ha ▸ hb ▸ γ

private lemma castShiftPath_cons {n : ℕ} (hn : 2 ≤ n) (dir : Fin (n - 2) → Bool)
    {a a' b b' c c' : DyckShiftQuiver (admissibleDyckShiftRel n hn dir)}
    (ha : a = a') (hb : b = b') (hc : c = c')
    (γ : Quiver.Path (V := DyckShiftQuiver (admissibleDyckShiftRel n hn dir)) a b)
    (e : b ⟶ c) (e' : b' ⟶ c') :
    (castShiftPath ha hb γ).cons e' = castShiftPath ha hc (γ.cons e) := by
  subst ha hb hc; cases e; cases e'; rfl

private lemma single_castShiftPath_rel {k : Type u} [Field k] {n : ℕ}
    {R : DyckShiftRel n} {a a' b b' : DyckShiftQuiver R} (ha : a = a') (hb : b = b')
    {γ₁ γ₂ : Quiver.Path (V := DyckShiftQuiver R) a b}
    (h : (dyckBaseIdeal k R).rel (singleHom k γ₁ 1) (singleHom k γ₂ 1)) :
    (dyckBaseIdeal k R).rel (singleHom k (castShiftPath ha hb γ₁) 1)
      (singleHom k (castShiftPath ha hb γ₂) 1) := by
  subst ha hb; exact h

private lemma rectHorizPath_irrel {n : ℕ} (hn : 2 ≤ n) (dir : Fin (n - 2) → Bool)
    {a b c₁ d₁ c₂ d₂ : Fin ((n - 2) + 1)}
    (hab : a ≤ b) (hcd₁ : c₁ ≤ d₁) (hv₁ : ValidIntervalHom dir a b c₁ d₁)
    (hcd₂ : c₂ ≤ d₂) (hv₂ : ValidIntervalHom dir a b c₂ d₂)
    (j : Fin ((n - 2) + 1)) (hj1 : rightRankEquiv dir b ≤ j)
    (hj2₁ : j ≤ rightRankEquiv dir d₁) (hj2₂ : j ≤ rightRankEquiv dir d₂) :
    ∀ (s : ℕ) (hs₁ : (leftRankEquiv dir a).val + s ≤ (leftRankEquiv dir c₁).val)
      (hs₂ : (leftRankEquiv dir a).val + s ≤ (leftRankEquiv dir c₂).val),
      rectHorizPath hn dir hab hcd₁ hv₁ j hj1 hj2₁ s hs₁ =
        rectHorizPath hn dir hab hcd₂ hv₂ j hj1 hj2₂ s hs₂
  | 0, _, _ => rfl
  | s + 1, hs₁, hs₂ => by
    dsimp only [rectHorizPath]
    rw [rectHorizPath_irrel hn dir hab hcd₁ hv₁ hcd₂ hv₂ j hj1 hj2₁ hj2₂ s
      (by omega) (by omega)]

private lemma rectVertPath_irrel {n : ℕ} (hn : 2 ≤ n) (dir : Fin (n - 2) → Bool)
    {a b c₁ d₁ c₂ d₂ : Fin ((n - 2) + 1)}
    (hab : a ≤ b) (hcd₁ : c₁ ≤ d₁) (hv₁ : ValidIntervalHom dir a b c₁ d₁)
    (hcd₂ : c₂ ≤ d₂) (hv₂ : ValidIntervalHom dir a b c₂ d₂)
    (i : Fin ((n - 2) + 1)) (hi1 : leftRankEquiv dir a ≤ i)
    (hi2₁ : i ≤ leftRankEquiv dir c₁) (hi2₂ : i ≤ leftRankEquiv dir c₂) :
    ∀ (t : ℕ) (ht₁ : (rightRankEquiv dir b).val + t ≤ (rightRankEquiv dir d₁).val)
      (ht₂ : (rightRankEquiv dir b).val + t ≤ (rightRankEquiv dir d₂).val),
      rectVertPath hn dir hab hcd₁ hv₁ i hi1 hi2₁ t ht₁ =
        rectVertPath hn dir hab hcd₂ hv₂ i hi1 hi2₂ t ht₂
  | 0, _, _ => rfl
  | t + 1, ht₁, ht₂ => by
    dsimp only [rectVertPath]
    rw [rectVertPath_irrel hn dir hab hcd₁ hv₁ hcd₂ hv₂ i hi1 hi2₁ hi2₂ t
      (by omega) (by omega)]

private noncomputable def canonRectPath {n : ℕ} (hn : 2 ≤ n) (dir : Fin (n - 2) → Bool)
    {p q : DyckShiftQuiver (admissibleDyckShiftRel n hn dir)}
    (hp : p.1.peakCount = n - 1) (hq : q.1.peakCount = n - 1)
    (hv : ValidIntervalHom dir (toPathFin hn (peakGenToPair hn p hp).1.1)
      (toPathFin hn (peakGenToPair hn p hp).1.2)
      (toPathFin hn (peakGenToPair hn q hq).1.1)
      (toPathFin hn (peakGenToPair hn q hq).1.2)) :
    Quiver.Path (V := DyckShiftQuiver (admissibleDyckShiftRel n hn dir)) p q := by
  let a := toPathFin hn (peakGenToPair hn p hp).1.1
  let b := toPathFin hn (peakGenToPair hn p hp).1.2
  let c := toPathFin hn (peakGenToPair hn q hq).1.1
  let d := toPathFin hn (peakGenToPair hn q hq).1.2
  have hab : a ≤ b := (peakGenToPair hn p hp).2
  have hcd : c ≤ d := (peakGenToPair hn q hq).2
  have hla : leftRankEquiv dir a ≤ leftRankEquiv dir c :=
    (leftRankEquiv_le_iff dir a c).mpr hv.2.2.1
  have hrb : rightRankEquiv dir b ≤ rightRankEquiv dir d :=
    (rightRankEquiv_le_iff dir b d).mpr hv.2.2.2
  let s := (leftRankEquiv dir c).val - (leftRankEquiv dir a).val
  let t := (rightRankEquiv dir d).val - (rightRankEquiv dir b).val
  have hs : (leftRankEquiv dir a).val + s = (leftRankEquiv dir c).val :=
    Nat.add_sub_of_le hla
  have ht : (rightRankEquiv dir b).val + t = (rightRankEquiv dir d).val :=
    Nat.add_sub_of_le hrb
  let i_s : Fin ((n - 2) + 1) :=
    ⟨(leftRankEquiv dir a).val + s, by have := (leftRankEquiv dir c).isLt; omega⟩
  let j_t : Fin ((n - 2) + 1) :=
    ⟨(rightRankEquiv dir b).val + t, by have := (rightRankEquiv dir d).isLt; omega⟩
  have hp_eq : gridPeakGen hn dir (leftRankEquiv dir a) (rightRankEquiv dir b)
      (rect_valid hn dir hab hcd hv le_rfl hla le_rfl hrb).2.2 = p := by
    dsimp [gridPeakGen]
    simp only [Equiv.symm_apply_apply]
    exact pairToPeakGen_peakGenToPair hn p hp
  have hq_eq : gridPeakGen hn dir i_s j_t
      (rect_valid hn dir hab hcd hv (Fin.le_def.mpr (by dsimp [i_s]; omega))
        (Fin.le_def.mpr hs.le) (Fin.le_def.mpr (by dsimp [j_t]; omega))
        (Fin.le_def.mpr ht.le)).2.2 = q := by
    have hi_eq : i_s = leftRankEquiv dir c := Fin.ext hs
    have hj_eq : j_t = rightRankEquiv dir d := Fin.ext ht
    dsimp [gridPeakGen]
    simp only [hi_eq, hj_eq, Equiv.symm_apply_apply]
    exact pairToPeakGen_peakGenToPair hn q hq
  let γH := rectHorizPath hn dir hab hcd hv (rightRankEquiv dir b) le_rfl hrb s hs.le
  let γV := rectVertPath hn dir hab hcd hv i_s
    (Fin.le_def.mpr (by dsimp [i_s]; omega)) (Fin.le_def.mpr hs.le) t ht.le
  exact castShiftPath hp_eq hq_eq (γH.comp γV)

private lemma grid_comp_congr {n : ℕ} (hn : 2 ≤ n) (dir : Fin (n - 2) → Bool)
    {a b c₁ d₁ c₂ d₂ : Fin ((n - 2) + 1)}
    (hab : a ≤ b) (hcd₁ : c₁ ≤ d₁) (hv₁ : ValidIntervalHom dir a b c₁ d₁)
    (hcd₂ : c₂ ≤ d₂) (hv₂ : ValidIntervalHom dir a b c₂ d₂)
    {p q : DyckShiftQuiver (admissibleDyckShiftRel n hn dir)}
    (s₁ s₂ t₁ t₂ : ℕ) (hs : s₁ = s₂) (ht : t₁ = t₂)
    (hs₁ : (leftRankEquiv dir a).val + s₁ ≤ (leftRankEquiv dir c₁).val)
    (hs₂ : (leftRankEquiv dir a).val + s₂ ≤ (leftRankEquiv dir c₂).val)
    (ht₁ : (rightRankEquiv dir b).val + t₁ ≤ (rightRankEquiv dir d₁).val)
    (ht₂ : (rightRankEquiv dir b).val + t₂ ≤ (rightRankEquiv dir d₂).val)
    (hp₁ : gridPeakGen hn dir (leftRankEquiv dir a) (rightRankEquiv dir b)
      (rect_valid hn dir hab hcd₁ hv₁ le_rfl ((leftRankEquiv_le_iff dir a c₁).mpr hv₁.2.2.1)
        le_rfl ((rightRankEquiv_le_iff dir b d₁).mpr hv₁.2.2.2)).2.2 = p)
    (hp₂ : gridPeakGen hn dir (leftRankEquiv dir a) (rightRankEquiv dir b)
      (rect_valid hn dir hab hcd₂ hv₂ le_rfl ((leftRankEquiv_le_iff dir a c₂).mpr hv₂.2.2.1)
        le_rfl ((rightRankEquiv_le_iff dir b d₂).mpr hv₂.2.2.2)).2.2 = p)
    (hq₁ : gridPeakGen hn dir
      ⟨(leftRankEquiv dir a).val + s₁, by have := (leftRankEquiv dir c₁).isLt; omega⟩
      ⟨(rightRankEquiv dir b).val + t₁, by have := (rightRankEquiv dir d₁).isLt; omega⟩
      (rect_valid hn dir hab hcd₁ hv₁ (Fin.le_def.mpr (by dsimp; omega))
        (Fin.le_def.mpr hs₁) (Fin.le_def.mpr (by dsimp; omega))
        (Fin.le_def.mpr ht₁)).2.2 = q)
    (hq₂ : gridPeakGen hn dir
      ⟨(leftRankEquiv dir a).val + s₂, by have := (leftRankEquiv dir c₂).isLt; omega⟩
      ⟨(rightRankEquiv dir b).val + t₂, by have := (rightRankEquiv dir d₂).isLt; omega⟩
      (rect_valid hn dir hab hcd₂ hv₂ (Fin.le_def.mpr (by dsimp; omega))
        (Fin.le_def.mpr hs₂) (Fin.le_def.mpr (by dsimp; omega))
        (Fin.le_def.mpr ht₂)).2.2 = q) :
    castShiftPath hp₁ hq₁
      ((rectHorizPath hn dir hab hcd₁ hv₁ (rightRankEquiv dir b) le_rfl
          ((rightRankEquiv_le_iff dir b d₁).mpr hv₁.2.2.2) s₁ hs₁).comp
        (rectVertPath hn dir hab hcd₁ hv₁
          ⟨(leftRankEquiv dir a).val + s₁, by have := (leftRankEquiv dir c₁).isLt; omega⟩
          (Fin.le_def.mpr (by dsimp; omega)) (Fin.le_def.mpr hs₁) t₁ ht₁)) =
    castShiftPath hp₂ hq₂
      ((rectHorizPath hn dir hab hcd₂ hv₂ (rightRankEquiv dir b) le_rfl
          ((rightRankEquiv_le_iff dir b d₂).mpr hv₂.2.2.2) s₂ hs₂).comp
        (rectVertPath hn dir hab hcd₂ hv₂
          ⟨(leftRankEquiv dir a).val + s₂, by have := (leftRankEquiv dir c₂).isLt; omega⟩
          (Fin.le_def.mpr (by dsimp; omega)) (Fin.le_def.mpr hs₂) t₂ ht₂)) := by
  subst hs ht
  rw [rectHorizPath_irrel hn dir hab hcd₁ hv₁ hcd₂ hv₂ _ _ _ _ s₁ hs₁ hs₂,
    rectVertPath_irrel hn dir hab hcd₁ hv₁ hcd₂ hv₂ _ _ _ _ t₁ ht₁ ht₂]

private lemma pathSuppInter_canonRectPath_subset {n : ℕ} (hn : 2 ≤ n) (dir : Fin (n - 2) → Bool)
    {p q : DyckShiftQuiver (admissibleDyckShiftRel n hn dir)}
    (hp : p.1.peakCount = n - 1) (hq : q.1.peakCount = n - 1)
    (hv : ValidIntervalHom dir (toPathFin hn (peakGenToPair hn p hp).1.1)
      (toPathFin hn (peakGenToPair hn p hp).1.2)
      (toPathFin hn (peakGenToPair hn q hq).1.1)
      (toPathFin hn (peakGenToPair hn q hq).1.2)) :
    pathSuppInter (R := admissibleDyckShiftRel n hn dir) (canonRectPath hn dir hp hq hv) =
      dyckSupp n p ∩ dyckSupp n q := by
  let a := toPathFin hn (peakGenToPair hn p hp).1.1
  let b := toPathFin hn (peakGenToPair hn p hp).1.2
  let c := toPathFin hn (peakGenToPair hn q hq).1.1
  let d := toPathFin hn (peakGenToPair hn q hq).1.2
  have hab : a ≤ b := (peakGenToPair hn p hp).2; have hcd : c ≤ d := (peakGenToPair hn q hq).2
  refine Finset.Subset.antisymm (fun x hx ↦ Finset.mem_inter.mpr
    ⟨pathSuppInter_subset_left _ hx, pathSuppInter_subset_right _ hx⟩) ?_
  have hrect_mem : ∀ {r₁ : DyckShiftQuiver (admissibleDyckShiftRel n hn dir)}
      (γ : Quiver.Path (V := DyckShiftQuiver (admissibleDyckShiftRel n hn dir)) p r₁)
      (_ : Quiver.Path (V := DyckShiftQuiver (admissibleDyckShiftRel n hn dir)) r₁ q),
      dyckSupp n p ∩ dyckSupp n q ⊆
        pathSuppInter (R := admissibleDyckShiftRel n hn dir) γ := by
    intro r₁ γ δ; induction γ with
    | nil => rw [pathSuppInter_nil]; exact Finset.inter_subset_left
    | @cons r_prev r_curr γ' e ih =>
      obtain ⟨hr₁, hmon1⟩ := path_ranks_monotone hp (γ'.cons e)
      obtain ⟨hq', hmon2⟩ := path_ranks_monotone hr₁ δ; cases Subsingleton.elim hq' hq
      rw [pathSuppInter_cons (n := n) (R := admissibleDyckShiftRel n hn dir) γ' e]
      refine Finset.subset_inter (ih ((Quiver.Hom.toPath (V := DyckShiftQuiver
        (admissibleDyckShiftRel n hn dir)) e).comp δ)) fun x hx ↦ ?_
      rw [Finset.mem_inter, mem_dyckSupp_of_peak hn p hp, mem_dyckSupp_of_peak hn q hq] at hx
      rw [mem_dyckSupp_of_peak hn r_curr hr₁]
      have hrv := rect_valid hn dir hab hcd hv hmon1.1 hmon2.1 hmon1.2 hmon2.2
      simp only [Equiv.symm_apply_apply] at hrv
      exact ⟨Fin.le_def.mpr (hrv.1.trans (max_le hx.1.1 hx.2.1)),
        Fin.le_def.mpr ((le_min hx.1.2 hx.2.2).trans hrv.2.1)⟩
  exact hrect_mem (canonRectPath hn dir hp hq hv)
    (@Quiver.Path.nil (DyckShiftQuiver (admissibleDyckShiftRel n hn dir)) _ q)

private lemma pathToRepHom_canonRectPath (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n)
    (dir : Fin (n - 2) → Bool)
    {p q : DyckShiftQuiver (admissibleDyckShiftRel n hn dir)}
    (hp : p.1.peakCount = n - 1) (hq : q.1.peakCount = n - 1)
    (hv : ValidIntervalHom dir (toPathFin hn (peakGenToPair hn p hp).1.1)
      (toPathFin hn (peakGenToPair hn p hp).1.2)
      (toPathFin hn (peakGenToPair hn q hq).1.1)
      (toPathFin hn (peakGenToPair hn q hq).1.2)) :
    pathToRepHom k hn dir (canonRectPath hn dir hp hq hv) =
      eqToHom (genToRepObj_of_peak k hn dir ⟨p⟩ hp) ≫ intervalStdHom k hv ≫
        eqToHom (genToRepObj_of_peak k hn dir ⟨q⟩ hq).symm := by
  let h1 := genToRepObj_of_peak k hn dir ⟨p⟩ hp; let h2 := genToRepObj_of_peak k hn dir ⟨q⟩ hq
  suffices h : eqToHom h1.symm ≫ pathToRepHom k hn dir (canonRectPath hn dir hp hq hv) ≫
      eqToHom h2 = intervalStdHom k hv by
    simpa [Category.assoc] using congrArg (fun m ↦ eqToHom h1 ≫ m ≫ eqToHom h2.symm) h
  refine intervalFinDimHom_eq_of_coord _ _ fun v ↦ ?_
  rw [pathToRepHom_coord hn dir hp hq (canonRectPath hn dir hp hq hv) v,
    pathSuppInter_canonRectPath_subset hn dir hp hq hv, coord_intervalStdHom_generator k hv v]
  let vFin : Fin (n - 1) := ⟨v.val.val, by have := v.val.isLt; omega⟩
  have hiff : vFin ∈ dyckSupp n p ∩ dyckSupp n q ↔
      ((⟨toPathFin hn (peakGenToPair hn p hp).1.1⟩ : TauCeti.OrientedPathQuiver (n - 2) dir) ≤ v ∧
          v ≤ ⟨toPathFin hn (peakGenToPair hn p hp).1.2⟩) ∧
        (⟨toPathFin hn (peakGenToPair hn q hq).1.1⟩ ≤ v ∧
          v ≤ ⟨toPathFin hn (peakGenToPair hn q hq).1.2⟩) := by
    rw [Finset.mem_inter, mem_dyckSupp_of_peak hn p hp vFin, mem_dyckSupp_of_peak hn q hq vFin]; rfl
  by_cases hm : vFin ∈ dyckSupp n p ∩ dyckSupp n q
  · rw [ite_eq_left hm, ite_eq_left (hiff.mp hm)]
  · rw [ite_eq_right hm, ite_eq_right (fun h ↦ hm (hiff.mpr h))]

private lemma path_rank_sum {n : ℕ} {hn : 2 ≤ n} {dir : Fin (n - 2) → Bool}
    {p q : DyckShiftQuiver (admissibleDyckShiftRel n hn dir)} (hp : p.1.peakCount = n - 1)
    (γ : Quiver.Path (V := DyckShiftQuiver (admissibleDyckShiftRel n hn dir)) p q) :
    ∃ hq : q.1.peakCount = n - 1,
      (leftRankEquiv dir (toPathFin hn (peakGenToPair hn q hq).1.1)).val +
        (rightRankEquiv dir (toPathFin hn (peakGenToPair hn q hq).1.2)).val =
      (leftRankEquiv dir (toPathFin hn (peakGenToPair hn p hp).1.1)).val +
        (rightRankEquiv dir (toPathFin hn (peakGenToPair hn p hp).1.2)).val + γ.length := by
  induction γ with
  | nil => exact ⟨hp, by simp⟩
  | cons δ e ih =>
    have hlen : (@Quiver.Path.cons (DyckShiftQuiver (admissibleDyckShiftRel n hn dir))
        _ _ _ _ δ e).length = δ.length + 1 := rfl
    obtain ⟨hr, ihr⟩ := ih; obtain ⟨⟨hr', hq, hstep⟩⟩ := e; cases Subsingleton.elim hr' hr
    rcases hstep with ⟨hl, hdb⟩ | ⟨hca, hr_step⟩ <;> [exact ⟨hq, by rw [hlen, hl, hdb]; omega⟩;
      exact ⟨hq, by rw [hlen, hca, hr_step]; omega⟩]

private lemma eq_nil_of_length_zero {V : Type*} [Quiver V] {p : V} :
    ∀ {q : V} (γ : Quiver.Path p q) (h : q = p), γ.length = 0 → γ = h ▸ Quiver.Path.nil
  | _, .nil, rfl, _ => rfl
  | _, .cons _ _, _, hlen => by simp at hlen

private lemma any_path_rel_canonRectPath (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n)
    (dir : Fin (n - 2) → Bool)
    {p q : DyckShiftQuiver (admissibleDyckShiftRel n hn dir)}
    (hp : p.1.peakCount = n - 1) (hq : q.1.peakCount = n - 1)
    (hv : ValidIntervalHom dir (toPathFin hn (peakGenToPair hn p hp).1.1)
      (toPathFin hn (peakGenToPair hn p hp).1.2)
      (toPathFin hn (peakGenToPair hn q hq).1.1)
      (toPathFin hn (peakGenToPair hn q hq).1.2))
    (γ : Quiver.Path (V := DyckShiftQuiver (admissibleDyckShiftRel n hn dir)) p q) :
    (dyckBaseIdeal k (admissibleDyckShiftRel n hn dir)).rel
      (Finsupp.single γ (1 : k) : FreeShiftPathCat.mk p ⟶ FreeShiftPathCat.mk q)
      (Finsupp.single (canonRectPath hn dir hp hq hv) (1 : k) :
        FreeShiftPathCat.mk p ⟶ FreeShiftPathCat.mk q) := by
  let R := admissibleDyckShiftRel n hn dir
  induction γ with
  | nil =>
    obtain ⟨hp', hsum⟩ := path_rank_sum hp (canonRectPath hn dir hp hq hv)
    cases Subsingleton.elim hp' hp
    rw [eq_nil_of_length_zero (canonRectPath hn dir hp hq hv) rfl (by omega)]
    exact idealRel_refl (dyckBaseIdeal k R) _
  | @cons r q δ e ih =>
    obtain ⟨hr, hmon1⟩ := path_ranks_monotone hp δ
    obtain ⟨hq', hmon2⟩ := path_ranks_monotone hr
      (Quiver.Hom.toPath (V := DyckShiftQuiver R) e)
    cases Subsingleton.elim hq' hq
    let a := toPathFin hn (peakGenToPair hn p hp).1.1
    let b := toPathFin hn (peakGenToPair hn p hp).1.2
    let c := toPathFin hn (peakGenToPair hn q hq).1.1
    let d := toPathFin hn (peakGenToPair hn q hq).1.2
    let ar := toPathFin hn (peakGenToPair hn r hr).1.1
    let br := toPathFin hn (peakGenToPair hn r hr).1.2
    have hrv := rect_valid hn dir (peakGenToPair hn p hp).2 (peakGenToPair hn q hq).2 hv
      hmon1.1 hmon2.1 hmon1.2 hmon2.2
    simp only [Equiv.symm_apply_apply] at hrv
    have hv_r : ValidIntervalHom dir a b ar br := by
      refine ⟨Fin.le_def.mpr ?_, Fin.le_def.mpr ?_,
        (leftRankEquiv_le_iff dir a ar).mp hmon1.1,
        (rightRankEquiv_le_iff dir b br).mp hmon1.2⟩
      · have h1 : max a.val c.val ≤ min b.val d.val :=
          max_le (le_min (peakGenToPair hn p hp).2 hv.1) (le_min hv.2.1 (peakGenToPair hn q hq).2)
        have h2 : a.val ≤ max a.val c.val := le_max_left _ _
        have h3 : min b.val d.val ≤ br.val := hrv.2.1
        omega
      · have h1 : ar.val ≤ max a.val c.val := hrv.1
        have h2 : max a.val c.val ≤ min b.val d.val :=
          max_le (le_min (peakGenToPair hn p hp).2 hv.1) (le_min hv.2.1 (peakGenToPair hn q hq).2)
        have h3 : min b.val d.val ≤ b.val := min_le_left _ _
        omega
    have ih_r := ih hr hv_r
    have hstep1 := idealRel_comp_right (dyckBaseIdeal k R)
      (singleHom k (Quiver.Hom.toPath (V := DyckShiftQuiver R) e) 1) ih_r
    rw [single_comp_eq, single_comp_eq] at hstep1
    have hcons_eq : δ.comp (Quiver.Hom.toPath (V := DyckShiftQuiver R) e) = δ.cons e := rfl
    rw [hcons_eq] at hstep1
    refine idealRel_trans (dyckBaseIdeal k R) hstep1 ?_
    obtain ⟨hr_e, hq_e, hstep_e⟩ := e.down
    cases Subsingleton.elim hr_e hr; cases Subsingleton.elim hq_e hq
    dsimp only at hstep_e
    let hab := (peakGenToPair hn p hp).2; let hcd := (peakGenToPair hn q hq).2
    let hla : leftRankEquiv dir a ≤ leftRankEquiv dir c :=
      (leftRankEquiv_le_iff dir a c).mpr hv.2.2.1
    let hrb : rightRankEquiv dir b ≤ rightRankEquiv dir d :=
      (rightRankEquiv_le_iff dir b d).mpr hv.2.2.2
    have hp_grid : p = gridPeakGen hn dir (leftRankEquiv dir a) (rightRankEquiv dir b)
        (rect_valid hn dir hab hcd hv le_rfl hla le_rfl hrb).2.2 := by
      dsimp [gridPeakGen]; simp only [Equiv.symm_apply_apply]
      exact (pairToPeakGen_peakGenToPair hn p hp).symm
    have hr_grid : r = gridPeakGen hn dir (leftRankEquiv dir ar) (rightRankEquiv dir br)
        (rect_valid hn dir hab hcd hv hmon1.1 hmon2.1 hmon1.2 hmon2.2).2.2 := by
      dsimp [gridPeakGen]; simp only [Equiv.symm_apply_apply]
      exact (pairToPeakGen_peakGenToPair hn r hr).symm
    have hq_grid : q = gridPeakGen hn dir (leftRankEquiv dir c) (rightRankEquiv dir d)
        (rect_valid hn dir hab hcd hv hla le_rfl hrb le_rfl).2.2 := by
      dsimp [gridPeakGen]; simp only [Equiv.symm_apply_apply]
      exact (pairToPeakGen_peakGenToPair hn q hq).symm
    rcases hstep_e with ⟨hl_step, hdb⟩ | ⟨hca, hr_step⟩
    · have hbr_d : br = d := by dsimp [br, d]; rw [hdb]
      let s := (leftRankEquiv dir ar).val - (leftRankEquiv dir a).val
      let t := (rightRankEquiv dir d).val - (rightRankEquiv dir b).val
      have hs : (leftRankEquiv dir a).val + s = (leftRankEquiv dir ar).val :=
        Nat.add_sub_of_le hmon1.1
      have hs1 : (leftRankEquiv dir a).val + (s + 1) = (leftRankEquiv dir c).val := by
        have hc_ar : (leftRankEquiv dir c).val = (leftRankEquiv dir ar).val + 1 := hl_step
        dsimp [s] at *; omega
      have ht : (rightRankEquiv dir b).val + t = (rightRankEquiv dir d).val :=
        Nat.add_sub_of_le hrb
      have hs_le : (leftRankEquiv dir a).val + s ≤ (leftRankEquiv dir c).val :=
        Nat.le_of_lt (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) hs1)
      let i_s : Fin ((n - 2) + 1) :=
        ⟨(leftRankEquiv dir a).val + s, Nat.lt_of_le_of_lt hs_le (leftRankEquiv dir c).isLt⟩
      let i_s1 : Fin ((n - 2) + 1) :=
        ⟨(leftRankEquiv dir a).val + (s + 1),
          Nat.lt_of_le_of_lt hs1.le (leftRankEquiv dir c).isLt⟩
      let j_t : Fin ((n - 2) + 1) :=
        ⟨(rightRankEquiv dir b).val + t, Nat.lt_of_le_of_lt ht.le (rightRankEquiv dir d).isLt⟩
      have hi_step : i_s1.val = i_s.val + 1 := Nat.add_assoc _ s 1
      have hcomm := vertPath_comp_horizEdge_rel k hn dir hab hcd hv hi_step
        (Fin.le_def.mpr (Nat.le_add_right _ _)) (Fin.le_def.mpr hs1.le) t ht.le
      let γH_s := rectHorizPath hn dir hab hcd hv (rightRankEquiv dir b) le_rfl hrb s hs_le
      have hleft := idealRel_comp_left (dyckBaseIdeal k R) (singleHom k γH_s 1) hcomm
      rw [single_comp_eq, single_comp_eq] at hleft
      have hp0 := hp_grid.symm
      have hr0 : gridPeakGen hn dir i_s j_t
          (rect_valid hn dir hab hcd hv (Fin.le_def.mpr (Nat.le_add_right _ _))
            (Fin.le_def.mpr hs_le) (Fin.le_def.mpr (Nat.le_add_right _ _))
            (Fin.le_def.mpr ht.le)).2.2 = r := by
        have hi_eq : i_s = leftRankEquiv dir ar := Fin.ext hs
        have hj_eq : j_t = rightRankEquiv dir br := Fin.ext (by rw [hbr_d]; exact ht)
        simp only [hi_eq, hj_eq]; exact hr_grid.symm
      have hq0 : gridPeakGen hn dir i_s1 j_t
          (rect_valid hn dir hab hcd hv (Fin.le_def.mpr (Nat.le_add_right _ _))
            (Fin.le_def.mpr hs1.le) (Fin.le_def.mpr (Nat.le_add_right _ _))
            (Fin.le_def.mpr ht.le)).2.2 = q := by
        have hi_eq : i_s1 = leftRankEquiv dir c := Fin.ext hs1
        have hj_eq : j_t = rightRankEquiv dir d := Fin.ext ht
        simp only [hi_eq, hj_eq]; exact hq_grid.symm
      have hrel := single_castShiftPath_rel hp0 hq0 hleft
      let hi_s_1 : leftRankEquiv dir a ≤ i_s := Fin.le_def.mpr (Nat.le_add_right _ _)
      let hi_s_2 : i_s ≤ leftRankEquiv dir c := Fin.le_def.mpr hs_le
      let hi_s1_1 : leftRankEquiv dir a ≤ i_s1 := Fin.le_def.mpr (Nat.le_add_right _ _)
      let hi_s1_2 : i_s1 ≤ leftRankEquiv dir c := Fin.le_def.mpr hs1.le
      let hj_t_1 : rightRankEquiv dir b ≤ j_t := Fin.le_def.mpr (Nat.le_add_right _ _)
      let hj_t_2 : j_t ≤ rightRankEquiv dir d := Fin.le_def.mpr ht.le
      let e_top := gridHorizEdge hn dir hi_step
        (rect_valid hn dir hab hcd hv hi_s_1 hi_s_2 hj_t_1 hj_t_2).2.2
        (rect_valid hn dir hab hcd hv hi_s1_1 hi_s1_2 hj_t_1 hj_t_2).2.2
      let e_bot := gridHorizEdge hn dir hi_step
        (rect_valid hn dir hab hcd hv hi_s_1 hi_s_2 le_rfl hrb).2.2
        (rect_valid hn dir hab hcd hv hi_s1_1 hi_s1_2 le_rfl hrb).2.2
      have hlhs : (canonRectPath hn dir hp hr hv_r).comp
          (Quiver.Hom.toPath (V := DyckShiftQuiver R) e) =
          castShiftPath hp0 hq0 (γH_s.comp
            ((rectVertPath hn dir hab hcd hv i_s hi_s_1 hi_s_2 t ht.le).cons e_top)) := by
        have hcr : canonRectPath hn dir hp hr hv_r =
            castShiftPath hp0 hr0 (γH_s.comp
              (rectVertPath hn dir hab hcd hv i_s hi_s_1 hi_s_2 t ht.le)) :=
          grid_comp_congr hn dir hab (peakGenToPair hn r hr).2 hv_r hcd hv
            _ s _ t rfl (by change (rightRankEquiv dir br).val - _ = t; rw [hbr_d])
            _ hs_le _ ht.le _ hp0 _ hr0
        change (canonRectPath hn dir hp hr hv_r).cons e = _
        rw [hcr, castShiftPath_cons hn dir hp0 hr0 hq0 _ e_top e]; rfl
      have hrhs : canonRectPath hn dir hp hq hv =
          castShiftPath hp0 hq0 (γH_s.comp
            ((Quiver.Hom.toPath (V := DyckShiftQuiver R) e_bot).comp
              (rectVertPath hn dir hab hcd hv i_s1 hi_s1_1 hi_s1_2 t ht.le))) := by
        have hcq : canonRectPath hn dir hp hq hv =
            castShiftPath hp0 hq0
              ((rectHorizPath hn dir hab hcd hv (rightRankEquiv dir b) le_rfl hrb
                (s + 1) hs1.le).comp
                (rectVertPath hn dir hab hcd hv i_s1 hi_s1_1 hi_s1_2 t ht.le)) :=
          grid_comp_congr hn dir hab hcd hv hcd hv _ (s + 1) _ t
            (Nat.sub_eq_of_eq_add' hs1.symm) rfl _ hs1.le _ ht.le _ hp0 _ hq0
        rw [hcq]; refine congrArg (castShiftPath hp0 hq0) ?_
        dsimp only [rectHorizPath]; rw [← Quiver.Path.comp_assoc]; rfl
      rw [hlhs, hrhs]; exact hrel
    · have har_c : ar = c := by dsimp [ar, c]; rw [hca]
      let s := (leftRankEquiv dir c).val - (leftRankEquiv dir a).val
      let t := (rightRankEquiv dir br).val - (rightRankEquiv dir b).val
      have hs : (leftRankEquiv dir a).val + s = (leftRankEquiv dir c).val :=
        Nat.add_sub_of_le hla
      have ht : (rightRankEquiv dir b).val + t = (rightRankEquiv dir br).val :=
        Nat.add_sub_of_le hmon1.2
      have ht1 : (rightRankEquiv dir b).val + (t + 1) = (rightRankEquiv dir d).val := by
        have hd_br : (rightRankEquiv dir d).val = (rightRankEquiv dir br).val + 1 := hr_step
        dsimp [t] at *; omega
      have ht_le : (rightRankEquiv dir b).val + t ≤ (rightRankEquiv dir d).val :=
        Nat.le_of_lt (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) ht1)
      let i_s : Fin ((n - 2) + 1) :=
        ⟨(leftRankEquiv dir a).val + s, Nat.lt_of_le_of_lt hs.le (leftRankEquiv dir c).isLt⟩
      let j_t : Fin ((n - 2) + 1) :=
        ⟨(rightRankEquiv dir b).val + t, Nat.lt_of_le_of_lt ht_le (rightRankEquiv dir d).isLt⟩
      let j_t1 : Fin ((n - 2) + 1) :=
        ⟨(rightRankEquiv dir b).val + (t + 1),
          Nat.lt_of_le_of_lt ht1.le (rightRankEquiv dir d).isLt⟩
      have hj_step : j_t1.val = j_t.val + 1 := Nat.add_assoc _ t 1
      have hp0 := hp_grid.symm
      have hr0 : gridPeakGen hn dir i_s j_t
          (rect_valid hn dir hab hcd hv (Fin.le_def.mpr (Nat.le_add_right _ _))
            (Fin.le_def.mpr hs.le) (Fin.le_def.mpr (Nat.le_add_right _ _))
            (Fin.le_def.mpr ht_le)).2.2 = r := by
        have hi_eq : i_s = leftRankEquiv dir ar := Fin.ext (by rw [har_c]; exact hs)
        have hj_eq : j_t = rightRankEquiv dir br := Fin.ext ht
        simp only [hi_eq, hj_eq]; exact hr_grid.symm
      have hq0 : gridPeakGen hn dir i_s j_t1
          (rect_valid hn dir hab hcd hv (Fin.le_def.mpr (Nat.le_add_right _ _))
            (Fin.le_def.mpr hs.le) (Fin.le_def.mpr (Nat.le_add_right _ _))
            (Fin.le_def.mpr ht1.le)).2.2 = q := by
        have hi_eq : i_s = leftRankEquiv dir c := Fin.ext hs
        have hj_eq : j_t1 = rightRankEquiv dir d := Fin.ext ht1
        simp only [hi_eq, hj_eq]; exact hq_grid.symm
      have heq_path : (canonRectPath hn dir hp hr hv_r).comp
          (Quiver.Hom.toPath (V := DyckShiftQuiver R) e) =
          canonRectPath hn dir hp hq hv := by
        have hcr : canonRectPath hn dir hp hr hv_r =
            castShiftPath hp0 hr0
              ((rectHorizPath hn dir hab hcd hv (rightRankEquiv dir b) le_rfl hrb s hs.le).comp
                (rectVertPath hn dir hab hcd hv i_s _ _ t ht_le)) :=
          grid_comp_congr hn dir hab (peakGenToPair hn r hr).2 hv_r hcd hv
            _ s _ t (by change (leftRankEquiv dir ar).val - _ = s; rw [har_c])
            rfl _ hs.le _ ht_le _ hp0 _ hr0
        have hcq : canonRectPath hn dir hp hq hv =
            castShiftPath hp0 hq0
              ((rectHorizPath hn dir hab hcd hv (rightRankEquiv dir b) le_rfl hrb s hs.le).comp
                (rectVertPath hn dir hab hcd hv i_s _ _ (t + 1) ht1.le)) :=
          grid_comp_congr hn dir hab hcd hv hcd hv _ s _ (t + 1)
            rfl (Nat.sub_eq_of_eq_add' ht1.symm) _ hs.le _ ht1.le _ hp0 _ hq0
        change (canonRectPath hn dir hp hr hv_r).cons e = _
        rw [hcr, hcq, castShiftPath_cons hn dir hp0 hr0 hq0 _
          (gridVertEdge hn dir hj_step _ _) e]
        rfl
      change (dyckBaseIdeal k R).rel
        (singleHom k ((canonRectPath hn dir hp hr hv_r).comp
          (Quiver.Hom.toPath (V := DyckShiftQuiver R) e)) 1)
        (singleHom k (canonRectPath hn dir hp hq hv) 1)
      rw [heq_path]
      exact idealRel_refl (dyckBaseIdeal k R) _

private lemma entry_ker_subset_dyckBaseIdeal (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n)
    (dir : Fin (n - 2) → Bool)
    {p q : FreeShiftPathCat k (admissibleDyckShiftRel n hn dir)}
    (hp : p.as.1.peakCount = n - 1) (hq : q.as.1.peakCount = n - 1)
    (f : p ⟶ q) (hf : (freeShiftToRepFunctor k hn dir).map f = 0) :
    f ∈ (dyckBaseIdeal k (admissibleDyckShiftRel n hn dir)).hom p q := by
  classical
  let R := admissibleDyckShiftRel n hn dir
  let a := toPathFin hn (peakGenToPair hn p.as hp).1.1
  let b := toPathFin hn (peakGenToPair hn p.as hp).1.2
  let c := toPathFin hn (peakGenToPair hn q.as hq).1.1
  let d := toPathFin hn (peakGenToPair hn q.as hq).1.2
  let f' : Quiver.Path p.as q.as →₀ k := f
  have hf_eq : f = f'.sum fun γ s ↦ s • (Finsupp.single γ (1 : k) : p ⟶ q) := by
    change f' = f'.sum fun γ s ↦ s • Finsupp.single γ (1 : k)
    simp_rw [Finsupp.smul_single, smul_eq_mul, mul_one]; exact (Finsupp.sum_single f').symm
  by_cases hv : ValidIntervalHom dir a b c d
  · let γ₀ := canonRectPath hn dir hp hq hv
    have hdiff : f - (f'.sum fun _ s ↦ s) • (Finsupp.single γ₀ (1 : k) : p ⟶ q) ∈
        (dyckBaseIdeal k R).hom p q := by
      have hc_eq : (f'.sum fun _ s ↦ s) • (Finsupp.single γ₀ (1 : k) : p ⟶ q) =
          f'.sum fun _ s ↦ s • (Finsupp.single γ₀ (1 : k) : p ⟶ q) := by
        rw [Finsupp.sum, Finset.sum_smul]; rfl
      rw [hf_eq, hc_eq, Finsupp.sum, Finsupp.sum, ← Finset.sum_sub_distrib]
      refine sum_mem fun γ _ ↦ ?_
      rw [← smul_sub]
      refine (dyckBaseIdeal k R).smul_mem (f' γ) ?_
      rcases p with ⟨pa⟩; rcases q with ⟨qa⟩
      exact (TauCeti.MorphismIdeal.rel_iff _).mp (any_path_rel_canonRectPath k hn dir hp hq hv γ)
    have hmap_diff : (freeShiftToRepFunctor k hn dir).map
        (f - (f'.sum fun _ s ↦ s) • (Finsupp.single γ₀ (1 : k) : p ⟶ q)) = 0 :=
      (Functor.mem_kerIdeal_hom _).mp
        ((TauCeti.MorphismIdeal.le_def.mp (dyckBaseIdeal_le_kerIdeal k hn dir)) _ hdiff)
    rw [Functor.map_sub, hf, zero_sub, neg_eq_zero] at hmap_diff
    have hmap_single : (freeShiftToRepFunctor k hn dir).map
        ((f'.sum fun _ s ↦ s) • (Finsupp.single γ₀ (1 : k) : p ⟶ q)) =
        (f'.sum fun _ s ↦ s) • pathToRepHom k hn dir γ₀ := by
      let c₀ : k := f'.sum fun _ s ↦ s
      change ((c₀ • (Finsupp.single γ₀ (1 : k) : Quiver.Path p.as q.as →₀ k)).sum
        fun γ s ↦ s • pathToRepHom k hn dir γ) = c₀ • pathToRepHom k hn dir γ₀
      rw [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum_single_index (by simp)]
    rw [hmap_single, pathToRepHom_canonRectPath k hn dir hp hq hv] at hmap_diff
    have hstd_nz : eqToHom (genToRepObj_of_peak k hn dir p hp) ≫ intervalStdHom k hv ≫
        eqToHom (genToRepObj_of_peak k hn dir q hq).symm ≠ 0 := fun h0 ↦
      intervalStdHom_ne_zero k (peakGenToPair hn p.as hp).2 (peakGenToPair hn q.as hq).2 hv
        (by simpa [Category.assoc] using congrArg (fun m ↦
          eqToHom (genToRepObj_of_peak k hn dir p hp).symm ≫ m ≫
            eqToHom (genToRepObj_of_peak k hn dir q hq)) h0)
    rw [(smul_eq_zero.mp hmap_diff).resolve_right hstd_nz, zero_smul, sub_zero] at hdiff
    exact hdiff
  · rw [hf_eq, Finsupp.sum]
    refine sum_mem fun γ _ ↦ (dyckBaseIdeal k R).smul_mem (f' γ) ?_
    obtain ⟨hq', hmon⟩ := path_ranks_monotone hp γ; cases Subsingleton.elim hq' hq
    refine TauCeti.MorphismIdeal.subset_span _ _ (Or.inr ⟨γ, ?_, rfl⟩)
    rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
    have hxp := (mem_dyckSupp_of_peak hn p.as hp x).mp (pathSuppInter_subset_left γ hx)
    have hxq := (mem_dyckSupp_of_peak hn q.as hq x).mp (pathSuppInter_subset_right γ hx)
    exact hv ⟨Fin.le_def.mpr (hxp.1.trans hxq.2), Fin.le_def.mpr (hxq.1.trans hxp.2),
      (leftRankEquiv_le_iff dir a c).mp hmon.1, (rightRankEquiv_le_iff dir b d).mp hmon.2⟩

private lemma entry_surjective_on_peak (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n)
    (dir : Fin (n - 2) → Bool)
    {p q : FreeShiftPathCat k (admissibleDyckShiftRel n hn dir)}
    (hp : p.as.1.peakCount = n - 1) (hq : q.as.1.peakCount = n - 1)
    (φ : (freeShiftToRepFunctor k hn dir).obj p ⟶ (freeShiftToRepFunctor k hn dir).obj q) :
    ∃ f : p ⟶ q, (freeShiftToRepFunctor k hn dir).map f = φ := by
  classical
  rcases p with ⟨pa⟩; rcases q with ⟨qa⟩
  change genToRepObj k hn dir ⟨pa⟩ ⟶ genToRepObj k hn dir ⟨qa⟩ at φ
  let h1 := genToRepObj_of_peak k hn dir ⟨pa⟩ hp; let h2 := genToRepObj_of_peak k hn dir ⟨qa⟩ hq
  let φ' := eqToHom h1.symm ≫ φ ≫ eqToHom h2
  obtain ⟨hval, hnoval⟩ := intervalFinDimHom_characterize k
    (peakGenToPair hn pa hp).2 (peakGenToPair hn qa hq).2 φ'
  have hφ : φ = eqToHom h1 ≫ φ' ≫ eqToHom h2.symm := by dsimp [φ']; simp
  by_cases hv : ValidIntervalHom dir (toPathFin hn (peakGenToPair hn pa hp).1.1)
      (toPathFin hn (peakGenToPair hn pa hp).1.2)
      (toPathFin hn (peakGenToPair hn qa hq).1.1)
      (toPathFin hn (peakGenToPair hn qa hq).1.2)
  · obtain ⟨s, hs⟩ := hval hv; let γ₀ := canonRectPath hn dir hp hq hv
    refine ⟨Finsupp.single γ₀ s, ?_⟩
    change (Finsupp.single γ₀ s).sum (fun γ c ↦ c • pathToRepHom k hn dir γ) = φ
    rw [Finsupp.sum_single_index (by simp), pathToRepHom_canonRectPath k hn dir hp hq hv]
    simp only [hφ, hs hv, Linear.comp_smul, Linear.smul_comp]
  · exact ⟨0, by rw [Functor.map_zero, hφ, hnoval hv]; simp; rfl⟩

private lemma biproduct_matrix_id {ι : Type} [Finite ι] [DecidableEq ι] {D : Type*} [Category* D]
    [Preadditive D] [HasFiniteBiproducts D] (F : ι → D) :
    biproduct.matrix (fun i j ↦ if h : i = j then eqToHom (congrArg F h) else 0) = 𝟙 (⨁ F) := by
  apply biproduct.hom_ext'; intro i; apply biproduct.hom_ext; intro j
  rw [biproduct.ι_matrix, biproduct.lift_π, Category.comp_id]
  by_cases h : i = j <;> [ (subst h; simp); rw [dite_eq_right h, biproduct.ι_π_ne _ h] ]

private lemma biproduct_matrix_add {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂] {D : Type*}
    [Category* D] [Preadditive D] [HasFiniteBiproducts D] {F : ι₁ → D} {G : ι₂ → D}
    (m₁ m₂ : ∀ i j, F i ⟶ G j) :
    biproduct.matrix (fun i j ↦ m₁ i j + m₂ i j) = biproduct.matrix m₁ + biproduct.matrix m₂ := by
  apply biproduct.hom_ext'; intro i; apply biproduct.hom_ext; intro j
  rw [biproduct.ι_matrix, biproduct.lift_π, Preadditive.comp_add, Preadditive.add_comp,
    biproduct.ι_matrix, biproduct.lift_π, biproduct.ι_matrix, biproduct.lift_π]

private lemma biproduct_matrix_eq_zero {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂] {D : Type*}
    [Category* D] [Preadditive D] [HasFiniteBiproducts D] {F : ι₁ → D} {G : ι₂ → D}
    (m : ∀ i j, F i ⟶ G j) (h : ∀ i j, m i j = 0) : biproduct.matrix m = 0 := by
  apply biproduct.hom_ext'; intro i; apply biproduct.hom_ext; intro j
  rw [biproduct.ι_matrix, biproduct.lift_π, Limits.comp_zero, Limits.zero_comp, h i j]

private noncomputable def matShiftToRepFunctor (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n)
    (dir : Fin (n - 2) → Bool) :
    Mat_ (FreeShiftPathCat k (admissibleDyckShiftRel n hn dir)) ⥤ FinDimPathRep k dir where
  obj M := ⨁ fun i ↦ (freeShiftToRepFunctor k hn dir).obj (M.X i)
  map f := biproduct.matrix fun i j ↦ (freeShiftToRepFunctor k hn dir).map (f i j)
  map_id M := by
    classical
    have hid : (fun i j ↦ (freeShiftToRepFunctor k hn dir).map ((𝟙 M : M ⟶ M) i j)) =
        fun i j ↦ if h : i = j then
          eqToHom (congrArg (fun a ↦ (freeShiftToRepFunctor k hn dir).obj (M.X a)) h) else 0 := by
      funext i j; rw [Mat_.id_def]; dsimp only; split_ifs with h
      · subst h; simp
      · exact (freeShiftToRepFunctor k hn dir).map_zero _ _
    rw [hid]; exact biproduct_matrix_id _
  map_comp f g := by
    apply biproduct.hom_ext'; intro i; apply biproduct.hom_ext; intro l
    rw [biproduct.ι_matrix, biproduct.lift_π, Mat_.comp_apply, Functor.map_sum]
    simp only [Functor.map_comp]
    rw [← Category.assoc, biproduct.ι_matrix, Category.assoc, biproduct.matrix_π,
      biproduct.lift_desc]

private noncomputable instance instAdditiveMatShiftToRepFunctor (k : Type u) [Field k] {n : ℕ}
    (hn : 2 ≤ n) (dir : Fin (n - 2) → Bool) :
    (matShiftToRepFunctor k hn dir).Additive where
  map_add {M N} f g := by
    dsimp [matShiftToRepFunctor]
    have hadd : (fun i j ↦ (freeShiftToRepFunctor k hn dir).map (f i j + g i j)) =
        fun i j ↦ (freeShiftToRepFunctor k hn dir).map (f i j) +
          (freeShiftToRepFunctor k hn dir).map (g i j) := by
      funext i j; exact (freeShiftToRepFunctor k hn dir).map_add
    rw [hadd]; exact biproduct_matrix_add _ _

private lemma dyckPeakToRepFunctor_hker (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n)
    (dir : Fin (n - 2) → Bool) :
    dyckShiftIdeal k (admissibleDyckShiftRel n hn dir) ≤
      (matShiftToRepFunctor k hn dir).kerIdeal :=
  TauCeti.MorphismIdeal.le_def.mpr fun _ _ f hf ↦
    (Functor.mem_kerIdeal_hom _).mpr <| biproduct_matrix_eq_zero _ fun i j ↦
      (Functor.mem_kerIdeal_hom _).mp
        ((TauCeti.MorphismIdeal.le_def.mp (dyckBaseIdeal_le_kerIdeal k hn dir)) (f i j)
          ((TauCeti.MorphismIdeal.mem_mat_hom _).mp hf i j))

private noncomputable def dyckPeakToRepFunctor (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n)
    (dir : Fin (n - 2) → Bool) :
    dyckPathPeakSubcat k (admissibleDyckShiftRel n hn dir) ⥤ FinDimPathRep k dir :=
  ObjectProperty.ι (IsDyckPeakSubcatObj (k := k) (R := admissibleDyckShiftRel n hn dir)) ⋙
    (dyckShiftIdeal k (admissibleDyckShiftRel n hn dir)).lift (matShiftToRepFunctor k hn dir)
      (dyckPeakToRepFunctor_hker k hn dir)

/-- **Cañadas–Rios Subcategory Equivalence** (proved unconditionally under standard Lean axioms):
for any field `k`, `n ≥ 2`, and orientation `dir : Fin (n - 2) → Bool` of $\mathbb{A}_{n-1}$, the
`(n - 1)`-peak full subcategory `dyckPathPeakSubcat k (admissibleDyckShiftRel n hn dir)` is
categorically equivalent to `FinDimPathRep k dir`. -/
noncomputable def dyckPathPeakSubcatEquivFinDimQuiverRep
    (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n) (dir : Fin (n - 2) → Bool) :
    dyckPathPeakSubcat k (admissibleDyckShiftRel n hn dir) ≌ FinDimPathRep k dir := by
  let R := admissibleDyckShiftRel n hn dir; let Φ := dyckPeakToRepFunctor k hn dir
  have hFaithful : Φ.Faithful :=
    { map_injective := fun {X Y} f₁ f₂ heq ↦ by
        apply ObjectProperty.hom_ext
        obtain ⟨m₁, hm₁⟩ := (dyckShiftIdeal k R).quotientFunctor.map_surjective f₁.hom
        obtain ⟨m₂, hm₂⟩ := (dyckShiftIdeal k R).quotientFunctor.map_surjective f₂.hom
        rw [← hm₁, ← hm₂, (dyckShiftIdeal k R).quotientFunctor_map_eq_iff,
          mem_dyckShiftIdeal_hom]; intro i j
        refine entry_ker_subset_dyckBaseIdeal k hn dir (X.property i) (Y.property j)
          (m₁ i j - m₂ i j) ?_
        rw [Functor.map_sub, sub_eq_zero]
        have h1 : Φ.map f₁ = (matShiftToRepFunctor k hn dir).map m₁ := by
          change ((dyckShiftIdeal k R).lift (matShiftToRepFunctor k hn dir)
            (dyckPeakToRepFunctor_hker k hn dir)).map f₁.hom = _; rw [← hm₁]
          exact CategoryTheory.Quotient.lift_map_functor_map _ _ _ m₁
        have h2 : Φ.map f₂ = (matShiftToRepFunctor k hn dir).map m₂ := by
          change ((dyckShiftIdeal k R).lift (matShiftToRepFunctor k hn dir)
            (dyckPeakToRepFunctor_hker k hn dir)).map f₂.hom = _; rw [← hm₂]
          exact CategoryTheory.Quotient.lift_map_functor_map _ _ _ m₂
        have hmat : biproduct.matrix (fun a b ↦ (freeShiftToRepFunctor k hn dir).map (m₁ a b)) =
            biproduct.matrix (fun a b ↦ (freeShiftToRepFunctor k hn dir).map (m₂ a b)) :=
          h1.symm.trans (heq.trans h2)
        have hentry := congrArg
          (fun g ↦ (biproduct.ι (fun a ↦ (freeShiftToRepFunctor k hn dir).obj (X.obj.as.X a)) i ≫
            g) ≫ biproduct.π (fun b ↦ (freeShiftToRepFunctor k hn dir).obj (Y.obj.as.X b)) j) hmat
        simpa only [biproduct.ι_matrix, biproduct.lift_π] using hentry }
  have hFull : Φ.Full :=
    { map_surjective := fun {X Y} g ↦ by
        classical
        have hex : ∀ (i : X.obj.as.ι) (j : Y.obj.as.ι),
            ∃ mij : X.obj.as.X i ⟶ Y.obj.as.X j,
              (freeShiftToRepFunctor k hn dir).map mij =
                (biproduct.ι (fun a ↦ (freeShiftToRepFunctor k hn dir).obj (X.obj.as.X a)) i ≫
                  g) ≫
                  biproduct.π (fun b ↦ (freeShiftToRepFunctor k hn dir).obj (Y.obj.as.X b)) j :=
          fun i j ↦ entry_surjective_on_peak k hn dir (X.property i) (Y.property j) _
        choose m hm using hex; let mHom : X.obj.as ⟶ Y.obj.as := m
        refine ⟨ObjectProperty.homMk ((dyckShiftIdeal k R).quotientFunctor.map mHom), ?_⟩
        change ((dyckShiftIdeal k R).lift (matShiftToRepFunctor k hn dir)
          (dyckPeakToRepFunctor_hker k hn dir)).map
          ((dyckShiftIdeal k R).quotientFunctor.map mHom) = g
        rw [CategoryTheory.Quotient.lift_map_functor_map]; dsimp [matShiftToRepFunctor]
        apply biproduct.hom_ext'; intro i; apply biproduct.hom_ext; intro j
        rw [biproduct.ι_matrix, biproduct.lift_π]; exact hm i j }
  have hEssSurj : Φ.EssSurj :=
    { mem_essImage := fun W ↦ by
        obtain ⟨m, a, b, hab, ⟨eW⟩⟩ :=
          TauCeti.OrientedPathQuiver.exists_iso_biproduct_intervalRep W.obj W.property
        let pair (i : Fin m) : { x : Fin (n - 1) × Fin (n - 1) // x.1 ≤ x.2 } :=
          ⟨(ofPathFin hn (a i).val, ofPathFin hn (b i).val), hab i⟩
        let M : Mat_ (FreeShiftPathCat k R) := ⟨Fin m, fun i ↦ ⟨pairToPeakGen hn (pair i)⟩⟩
        have hM : IsDyckPeakSubcatObj (k := k) (R := R)
            ((dyckShiftIdeal k R).quotientFunctor.obj M) :=
          fun i ↦ peakCount_pairToPeakGen hn (pair i)
        let X : dyckPathPeakSubcat k R := ⟨(dyckShiftIdeal k R).quotientFunctor.obj M, hM⟩
        refine ⟨X, ⟨?_⟩⟩
        let P := TauCeti.IsFinDim.{u, 0, 0, u} k (TauCeti.OrientedPathQuiver (n - 2) dir)
        let ι := ObjectProperty.ι P
        have hcomp : ∀ i : Fin m,
            ι.obj ((freeShiftToRepFunctor k hn dir).obj (M.X i)) ≅
              TauCeti.OrientedPathQuiver.intervalRep k dir (a i) (b i) := fun i ↦ by
          have hp := peakCount_pairToPeakGen hn (pair i)
          have hpair : peakGenToPair hn (M.X i).as hp = pair i :=
            peakGenToPair_pairToPeakGen hn (pair i)
          have hobj : (freeShiftToRepFunctor k hn dir).obj (M.X i) =
              intervalFinDimObj k dir (a i).val (b i).val := by
            change genToRepObj k hn dir (M.X i) = _
            rw [genToRepObj_of_peak k hn dir (M.X i) hp,
              show toPathFin hn (peakGenToPair hn (M.X i).as hp).1.1 = (a i).val by rw [hpair],
              show toPathFin hn (peakGenToPair hn (M.X i).as hp).1.2 = (b i).val by rw [hpair]]
          exact ι.mapIso (eqToIso hobj)
        let eAmb : ι.obj (Φ.obj X) ≅ W.obj :=
          ι.mapIso (eqToIso (rfl : Φ.obj X = ⨁ fun i : Fin m ↦
            (freeShiftToRepFunctor k hn dir).obj (M.X i))) ≪≫
            ι.mapBiproduct (fun i : Fin m ↦ (freeShiftToRepFunctor k hn dir).obj (M.X i)) ≪≫
            biproduct.mapIso hcomp ≪≫ eW.symm
        exact ObjectProperty.isoMk (P := P) eAmb }
  have hEquiv : Φ.IsEquivalence := ⟨hFaithful, hFull, hEssSurj⟩
  exact Φ.asEquivalence

/-- **Abelianness of $\mathfrak{C}_{2n}$** (proved unconditionally under standard Lean axioms):
for any field `k`, `n ≥ 2`, and orientation `dir : Fin (n - 2) → Bool` of $\mathbb{A}_{n-1}$,
`dyckPathPeakSubcat k (admissibleDyckShiftRel n hn dir)` is an abelian category. -/
theorem abelian_dyckPathPeakSubcat
    (k : Type u) [Field k] {n : ℕ} (hn : 2 ≤ n) (dir : Fin (n - 2) → Bool) :
    Nonempty (CategoryTheory.Abelian
      (dyckPathPeakSubcat k (admissibleDyckShiftRel n hn dir))) :=
  ⟨CategoryTheory.abelianOfEquivalence
    (dyckPathPeakSubcatEquivFinDimQuiverRep k hn dir).functor⟩

end SubcategoryEquiv

end RepresentationTheory
