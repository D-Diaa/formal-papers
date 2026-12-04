module

public import PaperLib.SetTheory.FineStructureDeterminacy.InnerModelCardinals.Basic

/-!
# Internal Domination, Finiteness, Finite Choice, and Countability in Transitive ZF Models

Choice-free internal function, cardinal-domination, finiteness, finite-choice, and countability
calculus (under standard Lean axioms) over an arbitrary transitive $\mathrm{ZF}$-model class
`M : ZFClass.{u}`:

1. **Internal function and powerset operations (`PaperLib.ZFSet`, `PaperLib.ZFClass`)**:
   closure of any `M.IsZFModel` under `ZFSet.zfComp` (`PaperLib.ZFSet.zfComp_mem_of_isZFModel`),
   `ZFSet.zfInv` (`PaperLib.ZFSet.zfInv_mem_of_isZFModel`), relativized powersets
   `x.powerset.sep (· ∈ M)` (`PaperLib.ZFClass.IsZFModel.powerset_sep_mem`), singletons,
   insertions, Kuratowski pairs, binary unions, identity graphs
   (`PaperLib.ZFClass.IsZFModel.idFunc_mem`), `(Ordinal.omega0 : Ordinal.{u}).toZFSet`
   (`PaperLib.ZFClass.IsZFModel.toZFSet_omega0_mem`), and finite von Neumann ordinals
   (`PaperLib.ZFClass.IsZFModel.natToZFSet_mem`).
2. **Set-theoretic domination (`PaperLib.ZFClass.DomIn`)**:
   internal injection relation $u \preccurlyeq_M v$, preorder laws
   (`PaperLib.ZFClass.IsZFModel.domIn_refl`, `PaperLib.ZFClass.IsZFModel.domIn_trans`),
   subset monotonicity (`PaperLib.ZFClass.IsZFModel.domIn_of_subset`), and singleton-map domination
   into the relativized powerset (`PaperLib.ZFClass.IsZFModel.domIn_powerset_sep`).
3. **Finiteness, infiniteness, and unconditional finite choice (`PaperLib.ZFClass.IsFiniteIn`,
   `PaperLib.ZFClass.IsInfiniteIn`)**:
   finiteness of `∅`, `{a}`, and `insert a x`; infiniteness of `ω`; nonemptiness of `x` and
   `x \ {a}` for `M`-infinite `x` (`a ∈ x`); infinite dominating supersets
   (`PaperLib.ZFClass.IsZFModel.exists_isInfiniteIn_domIn`); and unconditional finite choice in
   $\mathrm{ZF}$ by induction on `ℕ` (`PaperLib.ZFClass.IsZFModel.exists_choice_of_isFiniteIn`).
4. **Countability and the countable dichotomy (`PaperLib.ZFClass.IsCountableIn`,
   `PaperLib.ZFClass.IsCountablyInfiniteIn`)**:
   countability and infiniteness of countably infinite sets (including `ω`), countability of finite
   sets, and the $\mathrm{ZF}$ countable dichotomy
   `PaperLib.ZFClass.IsZFModel.isCountableIn_iff_isFiniteIn_or_isCountablyInfiniteIn`.

## Main definitions

* `PaperLib.ZFClass.DomIn`: set-theoretic domination $u \preccurlyeq_M v$ inside a class
  `M : ZFClass.{u}`.
* `PaperLib.ZFClass.IsFiniteIn`: finiteness of `x` inside `M` via an internal bijection with a
  finite von Neumann ordinal.
* `PaperLib.ZFClass.IsInfiniteIn`: infiniteness of `x ∈ M` (`¬ PaperLib.ZFClass.IsFiniteIn M x`).
* `PaperLib.ZFClass.IsCountableIn`: countability of `x` inside `M` (`PaperLib.ZFClass.DomIn M x ω`).
* `PaperLib.ZFClass.IsCountablyInfiniteIn`: countable infiniteness of `x` inside `M` via an
  internal bijection from `ω` onto `x`.

## Main results

* `PaperLib.ZFSet.zfComp_mem_of_isZFModel`, `PaperLib.ZFSet.zfInv_mem_of_isZFModel`.
* `PaperLib.ZFClass.IsZFModel.powerset_sep_mem`, `PaperLib.ZFClass.IsZFModel.singleton_mem`,
  `PaperLib.ZFClass.IsZFModel.insert_mem`, `PaperLib.ZFClass.IsZFModel.pair_mem`,
  `PaperLib.ZFClass.IsZFModel.union_mem`, `PaperLib.ZFClass.IsZFModel.idFunc_mem`,
  `PaperLib.ZFClass.IsZFModel.toZFSet_omega0_mem`, `PaperLib.ZFClass.IsZFModel.natToZFSet_mem`.
* `PaperLib.ZFClass.domIn_def`, `PaperLib.ZFClass.domIn_iff`,
  `PaperLib.ZFClass.IsZFModel.domIn_refl`, `PaperLib.ZFClass.IsZFModel.domIn_trans`,
  `PaperLib.ZFClass.IsZFModel.domIn_of_subset`, `PaperLib.ZFClass.IsZFModel.domIn_powerset_sep`.
* `PaperLib.ZFClass.isFiniteIn_def`, `PaperLib.ZFClass.isFiniteIn_iff`,
  `PaperLib.ZFClass.isInfiniteIn_def`, `PaperLib.ZFClass.isInfiniteIn_iff`,
  `PaperLib.ZFClass.IsZFModel.isFiniteIn_empty`, `PaperLib.ZFClass.IsZFModel.isFiniteIn_insert`,
  `PaperLib.ZFClass.IsZFModel.isFiniteIn_singleton`,
  `PaperLib.ZFClass.IsZFModel.isInfiniteIn_omega0`, `PaperLib.ZFClass.IsInfiniteIn.ne_empty`,
  `PaperLib.ZFClass.IsZFModel.sdiff_singleton_ne_empty_of_isInfiniteIn`,
  `PaperLib.ZFClass.IsZFModel.exists_isInfiniteIn_domIn`,
  `PaperLib.ZFClass.IsZFModel.exists_choice_of_isFiniteIn`.
* `PaperLib.ZFClass.isCountableIn_def`, `PaperLib.ZFClass.isCountableIn_iff`,
  `PaperLib.ZFClass.isCountablyInfiniteIn_def`, `PaperLib.ZFClass.isCountablyInfiniteIn_iff`,
  `PaperLib.ZFClass.IsZFModel.isCountableIn_of_isCountablyInfiniteIn`,
  `PaperLib.ZFClass.IsZFModel.isInfiniteIn_of_isCountablyInfiniteIn`,
  `PaperLib.ZFClass.IsZFModel.isCountablyInfiniteIn_omega0`,
  `PaperLib.ZFClass.IsZFModel.isCountableIn_of_isFiniteIn`,
  `PaperLib.ZFClass.IsZFModel.isCountableIn_iff_isFiniteIn_or_isCountablyInfiniteIn`.

## References

* T. Jech, *Set Theory*, 3rd millennium ed., Springer-Verlag, Berlin, 2003,
  DOI `10.1007/3-540-44761-x`, ISBN `978-3-540-44085-7`.
* P. Howard and J. E. Rubin, *Consequences of the Axiom of Choice*, Mathematical Surveys and
  Monographs, vol. 59, American Mathematical Society, 1998, DOI `10.1090/surv/059`.
* H. Herrlich, *Axiom of Choice*, Lecture Notes in Mathematics, vol. 1876, Springer-Verlag,
  Berlin, 2006, DOI `10.1007/11601562`.
-/

public section

universe u

open Cardinal Ordinal ZFClass

/-! ### 1. Internal Function and Powerset Closure in Transitive ZF Models -/

namespace PaperLib.ZFSet

open _root_.ZFSet

/-- Composition graphs `ZFSet.zfComp A C f g` belong to any transitive $\mathrm{ZF}$-model class
`M` containing `A`, `C`, `f`, and `g`. -/
theorem zfComp_mem_of_isZFModel {M : ZFClass.{u}} (hM : M.IsZFModel)
    {A C f g : ZFSet.{u}} (hAM : A ∈ M) (hCM : C ∈ M) (hfM : f ∈ M) (hgM : g ∈ M) :
    zfComp A C f g ∈ M := by
  let htr := hM.isTransitiveClass
  refine (ZFClass.IsClassDefinable.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ⟨a, b, c, hp, h1, h2⟩ ↦
      ⟨⟨a, pair_left_mem htr (htr.mem_of_mem hfM h1)⟩,
        ⟨b, pair_right_mem htr (htr.mem_of_mem hfM h1)⟩,
        ⟨c, pair_right_mem htr (hp ▸ (xs 0).2)⟩, hp, h1, h2⟩,
      fun ⟨a, b, c, hp, h1, h2⟩ ↦ ⟨a.1, b.1, c.1, hp, h1, h2⟩⟩) <|
    ZFClass.IsClassDefinable.ex (ZFClass.IsClassDefinable.ex (ZFClass.IsClassDefinable.ex
      (((ZFClass.isClassDefinable_isPair htr).relabel ![2, 0, 3]).and
      ((ZFClass.isClassDefinable_pairMem_const htr ⟨f, hfM⟩ 2 1).and
        (ZFClass.isClassDefinable_pairMem_const htr ⟨g, hgM⟩ 1 0)))))).sep_mem htr
    hM.satisfiesComprehension (hM.isRudimentaryClosed.prod_mem hAM hCM)

/-- Converse graphs `ZFSet.zfInv B A f` belong to any transitive $\mathrm{ZF}$-model class `M`
containing `A`, `B`, and `f`. -/
theorem zfInv_mem_of_isZFModel {M : ZFClass.{u}} (hM : M.IsZFModel)
    {A B f : ZFSet.{u}} (hAM : A ∈ M) (hBM : B ∈ M) (hfM : f ∈ M) :
    zfInv B A f ∈ M := by
  let htr := hM.isTransitiveClass
  refine (ZFClass.IsClassDefinable.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ⟨b, a, hp, h1⟩ ↦
      ⟨⟨b, pair_left_mem htr (hp ▸ (xs 0).2)⟩,
        ⟨a, pair_right_mem htr (hp ▸ (xs 0).2)⟩, hp, h1⟩,
      fun ⟨b, a, hp, h1⟩ ↦ ⟨b.1, a.1, hp, h1⟩⟩) <|
    ZFClass.IsClassDefinable.ex (ZFClass.IsClassDefinable.ex
      (((ZFClass.isClassDefinable_isPair htr).relabel ![1, 0, 2]).and
        (ZFClass.isClassDefinable_pairMem_const htr ⟨f, hfM⟩ 0 1)))).sep_mem htr
    hM.satisfiesComprehension (hM.isRudimentaryClosed.prod_mem hBM hAM)

end PaperLib.ZFSet

namespace PaperLib.ZFClass

section InternalClosure

variable {M : ZFClass.{u}}

/-- Every transitive $\mathrm{ZF}$-model class `M` contains the relativized powerset
`x.powerset.sep (· ∈ M)` of each `x ∈ M`. -/
theorem IsZFModel.powerset_sep_mem (hM : M.IsZFModel) {x : _root_.ZFSet.{u}} (hx : x ∈ M) :
    x.powerset.sep (· ∈ M) ∈ M :=
  hM.satisfiesPowerset.powerset_sep_mem hx

/-- Every transitive $\mathrm{ZF}$-model class is closed under singletons `{x}`. -/
theorem IsZFModel.singleton_mem (hM : M.IsZFModel) {x : _root_.ZFSet.{u}} (hx : x ∈ M) :
    ({x} : _root_.ZFSet.{u}) ∈ M :=
  hM.isRudimentaryClosed.singleton_mem hx

/-- Every transitive $\mathrm{ZF}$-model class is closed under element insertion `insert x y`. -/
theorem IsZFModel.insert_mem (hM : M.IsZFModel) {x y : _root_.ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) :
    insert x y ∈ M :=
  hM.isRudimentaryClosed.insert_mem hx hy

/-- Every transitive $\mathrm{ZF}$-model class is closed under Kuratowski ordered pairs
`ZFSet.pair x y`. -/
theorem IsZFModel.pair_mem (hM : M.IsZFModel) {x y : _root_.ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) :
    _root_.ZFSet.pair x y ∈ M :=
  hM.isRudimentaryClosed.pair_mem hx hy

/-- Every transitive $\mathrm{ZF}$-model class is closed under binary unions `x ∪ y`. -/
theorem IsZFModel.union_mem (hM : M.IsZFModel) {x y : _root_.ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) :
    x ∪ y ∈ M :=
  hM.isRudimentaryClosed.union_mem hx hy

private lemma inclFunc_mem (hM : M.IsZFModel) {u v : _root_.ZFSet.{u}} (hu : u ∈ M) (hv : v ∈ M) :
    (u.prod v).sep (fun p ↦ ∃ a ∈ u, p = _root_.ZFSet.pair a a) ∈ M := by
  let htr := hM.isTransitiveClass
  refine (IsClassDefinable.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ⟨a, ha, hp⟩ ↦ ⟨⟨a, htr.mem_of_mem hu ha⟩, ha, hp⟩,
      fun ⟨a, ha, hp⟩ ↦ ⟨a.1, ha, hp⟩⟩) <|
    IsClassDefinable.ex ((IsClassDefinable.of_mem_const 0 ⟨u, hu⟩).and
      ((isClassDefinable_isPair htr).relabel ![0, 0, 1]))).sep_mem htr
    hM.satisfiesComprehension (hM.isRudimentaryClosed.prod_mem hu hv)

private lemma isZFInjection_inclFunc {u v : _root_.ZFSet.{u}} (hsub : u ⊆ v) :
    _root_.ZFSet.IsZFInjection u v ((u.prod v).sep (fun p ↦ ∃ a ∈ u, p =
      _root_.ZFSet.pair a a)) := by
  refine ⟨⟨_root_.ZFSet.sep_subset, fun a ha ↦ ⟨a, _root_.ZFSet.mem_sep.mpr
    ⟨_root_.ZFSet.pair_mem_prod.mpr ⟨ha, hsub ha⟩, a, ha, rfl⟩, fun b hb ↦ ?_⟩⟩,
    fun a₁ _ a₂ _ b h1 h2 ↦ ?_⟩
  · obtain ⟨_, a', _, hp⟩ := _root_.ZFSet.mem_sep.mp hb
    obtain ⟨h1, h2⟩ := _root_.ZFSet.pair_injective hp
    exact h2.trans h1.symm
  · obtain ⟨_, x₁, _, hp1⟩ := _root_.ZFSet.mem_sep.mp h1
    obtain ⟨_, x₂, _, hp2⟩ := _root_.ZFSet.mem_sep.mp h2
    obtain ⟨hx1, hb1⟩ := _root_.ZFSet.pair_injective hp1
    obtain ⟨hx2, hb2⟩ := _root_.ZFSet.pair_injective hp2
    exact hx1.trans (hb1.symm.trans (hb2.trans hx2.symm))

private lemma isZFBijection_idFunc (x : _root_.ZFSet.{u}) :
    _root_.ZFSet.IsZFBijection x x ((x.prod x).sep (fun p ↦ ∃ a ∈ x, p =
      _root_.ZFSet.pair a a)) := by
  have hinj := isZFInjection_inclFunc (u := x) (v := x) fun _ h ↦ h
  exact ⟨hinj.1, hinj.2, fun b hb ↦ ⟨b, hb,
    _root_.ZFSet.mem_sep.mpr ⟨_root_.ZFSet.pair_mem_prod.mpr ⟨hb, hb⟩, b, hb, rfl⟩⟩⟩

/-- Every transitive $\mathrm{ZF}$-model class contains the identity function graph on any set
`x ∈ M`. -/
theorem IsZFModel.idFunc_mem (hM : M.IsZFModel) {x : _root_.ZFSet.{u}} (hx : x ∈ M) :
    (x.prod x).sep (fun p ↦ ∃ a ∈ x, p = _root_.ZFSet.pair a a) ∈ M :=
  inclFunc_mem hM hx hx

/-- Every transitive $\mathrm{ZF}$-model class contains `(Ordinal.omega0 : Ordinal.{u}).toZFSet`. -/
theorem IsZFModel.toZFSet_omega0_mem (hM : M.IsZFModel) :
    (Ordinal.omega0 : Ordinal.{u}).toZFSet ∈ M :=
  _root_.ZFSet.omega_eq_toZFSet_omega0 ▸ hM.isRudimentaryClosed.omega_mem

/-- Every transitive $\mathrm{ZF}$-model class contains every finite von Neumann ordinal
`(n : Ordinal.{u}).toZFSet`. -/
theorem IsZFModel.natToZFSet_mem (hM : M.IsZFModel) (n : ℕ) :
    (n : Ordinal.{u}).toZFSet ∈ M :=
  hM.isRudimentaryClosed.natCast_toZFSet_mem n

end InternalClosure

/-! ### 2. Set-Theoretic Domination in a Class -/

section Domination

variable {M : ZFClass.{u}}

/-- Set-theoretic domination $u \preccurlyeq_M v$ inside a class `M : ZFClass.{u}`: both `u` and
`v` belong to `M` and `M` contains the Kuratowski-pair graph of an injection from `u` into `v`. -/
def DomIn (M : ZFClass.{u}) (u v : _root_.ZFSet.{u}) : Prop :=
  u ∈ M ∧ v ∈ M ∧ ∃ f ∈ M, _root_.ZFSet.IsZFInjection u v f

theorem domIn_def (M : ZFClass.{u}) (u v : _root_.ZFSet.{u}) :
    DomIn M u v = (u ∈ M ∧ v ∈ M ∧ ∃ f ∈ M, _root_.ZFSet.IsZFInjection u v f) := by rfl

@[grind =] theorem domIn_iff {u v : _root_.ZFSet.{u}} :
    DomIn M u v ↔ u ∈ M ∧ v ∈ M ∧ ∃ f ∈ M, _root_.ZFSet.IsZFInjection u v f := by rfl

/-- Reflexivity of `PaperLib.ZFClass.DomIn` on elements of a transitive $\mathrm{ZF}$-model
class. -/
theorem IsZFModel.domIn_refl (hM : M.IsZFModel) {x : _root_.ZFSet.{u}} (hx : x ∈ M) : DomIn M x x :=
  ⟨hx, hx, _, IsZFModel.idFunc_mem hM hx, isZFInjection_inclFunc fun _ h ↦ h⟩

/-- Transitivity of `PaperLib.ZFClass.DomIn` in a transitive $\mathrm{ZF}$-model class. -/
theorem IsZFModel.domIn_trans (hM : M.IsZFModel) {u v w : _root_.ZFSet.{u}}
    (huv : DomIn M u v) (hvw : DomIn M v w) : DomIn M u w := by
  obtain ⟨hu, _, f, hfM, hf⟩ := huv
  obtain ⟨_, hw, g, hgM, hg⟩ := hvw
  exact ⟨hu, hw, _root_.ZFSet.zfComp u w f g,
    PaperLib.ZFSet.zfComp_mem_of_isZFModel hM hu hw hfM hgM,
    _root_.ZFSet.zfComp_isZFInjection hf hg⟩

/-- Subset inclusion between sets in a transitive $\mathrm{ZF}$-model class implies `DomIn`. -/
theorem IsZFModel.domIn_of_subset (hM : M.IsZFModel) {u v : _root_.ZFSet.{u}}
    (hu : u ∈ M) (hv : v ∈ M) (hsub : u ⊆ v) : DomIn M u v :=
  ⟨hu, hv, _, inclFunc_mem hM hu hv, isZFInjection_inclFunc hsub⟩

/-- Every `x ∈ M` is dominated in `M` by its relativized powerset `x.powerset.sep (· ∈ M)` via
the singleton map $a \mapsto \{a\}$. -/
theorem IsZFModel.domIn_powerset_sep (hM : M.IsZFModel) {x : _root_.ZFSet.{u}} (hx : x ∈ M) :
    DomIn M x (x.powerset.sep (· ∈ M)) := by
  let htr := hM.isTransitiveClass
  let P := x.powerset.sep (· ∈ M)
  have hPM : P ∈ M := IsZFModel.powerset_sep_mem hM hx
  let s := (x.prod P).sep (fun p ↦ ∃ a ∈ x, p = _root_.ZFSet.pair a {a})
  have hsM : s ∈ M := by
    refine (IsClassDefinable.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨fun ⟨a, ha, hp⟩ ↦ ?_, fun ⟨a, b, ha, hb, hp⟩ ↦ ?_⟩
      · have haM := htr.mem_of_mem hx ha
        exact ⟨⟨a, haM⟩, ⟨{a}, IsZFModel.singleton_mem hM haM⟩, ha, by ext; simp, hp⟩
      · exact ⟨a.1, ha, hp.trans (by rw [hb]; congr 1; ext; simp)⟩) <|
      IsClassDefinable.ex (IsClassDefinable.ex
        ((IsClassDefinable.of_mem_const 1 ⟨x, hx⟩).and
          (((isClassDefinable_isUpair htr).relabel ![1, 1, 0]).and
            ((isClassDefinable_isPair htr).relabel ![1, 0, 2]))))).sep_mem htr
      hM.satisfiesComprehension (hM.isRudimentaryClosed.prod_mem hx hPM)
  refine ⟨hx, hPM, s, hsM, ⟨⟨_root_.ZFSet.sep_subset, fun a ha ↦ ?_⟩, fun a₁ _ a₂ _ b h1 h2 ↦ ?_⟩⟩
  · have haP : ({a} : _root_.ZFSet.{u}) ∈ P := _root_.ZFSet.mem_sep.mpr
      ⟨_root_.ZFSet.mem_powerset.mpr fun z hz ↦ _root_.ZFSet.mem_singleton.mp hz ▸ ha,
        IsZFModel.singleton_mem hM (htr.mem_of_mem hx ha)⟩
    refine ⟨{a}, _root_.ZFSet.mem_sep.mpr ⟨_root_.ZFSet.pair_mem_prod.mpr ⟨ha, haP⟩, a, ha, rfl⟩,
      fun b hb ↦ ?_⟩
    obtain ⟨_, a', _, hp⟩ := _root_.ZFSet.mem_sep.mp hb
    obtain ⟨h1, h2⟩ := _root_.ZFSet.pair_injective hp
    exact h2.trans (by rw [h1])
  · obtain ⟨_, x₁, _, hp1⟩ := _root_.ZFSet.mem_sep.mp h1
    obtain ⟨_, x₂, _, hp2⟩ := _root_.ZFSet.mem_sep.mp h2
    obtain ⟨hx1, hb1⟩ := _root_.ZFSet.pair_injective hp1
    obtain ⟨hx2, hb2⟩ := _root_.ZFSet.pair_injective hp2
    have hsing : ({a₁} : _root_.ZFSet.{u}) = {a₂} := by rw [hx1, ← hb1, hb2, ← hx2]
    exact _root_.ZFSet.mem_singleton.mp (hsing ▸ _root_.ZFSet.mem_singleton.mpr rfl)

end Domination

/-! ### 3. Finiteness, Infiniteness, and Unconditional Finite Choice -/

section FinitenessAndFiniteChoice

variable {M : ZFClass.{u}}

/-- A set `x` is *finite in `M`* (`PaperLib.ZFClass.IsFiniteIn M x`) if `x ∈ M` and `M` contains
a bijection from some finite von Neumann ordinal `(n : Ordinal.{u}).toZFSet` onto `x`. -/
def IsFiniteIn (M : ZFClass.{u}) (x : _root_.ZFSet.{u}) : Prop :=
  x ∈ M ∧ ∃ n : ℕ, ∃ f ∈ M, _root_.ZFSet.IsZFBijection (n : Ordinal.{u}).toZFSet x f

theorem isFiniteIn_def (M : ZFClass.{u}) (x : _root_.ZFSet.{u}) :
    IsFiniteIn M x =
      (x ∈ M ∧ ∃ n : ℕ, ∃ f ∈ M, _root_.ZFSet.IsZFBijection (n : Ordinal.{u}).toZFSet x f) := by
  rfl

@[grind =] theorem isFiniteIn_iff {x : _root_.ZFSet.{u}} :
    IsFiniteIn M x ↔
      x ∈ M ∧ ∃ n : ℕ, ∃ f ∈ M, _root_.ZFSet.IsZFBijection (n : Ordinal.{u}).toZFSet x f := by
  rfl

/-- A set `x` is *infinite in `M`* (`PaperLib.ZFClass.IsInfiniteIn M x`) if `x ∈ M` and `x` is
not finite in `M`. -/
def IsInfiniteIn (M : ZFClass.{u}) (x : _root_.ZFSet.{u}) : Prop :=
  x ∈ M ∧ ¬ IsFiniteIn M x

theorem isInfiniteIn_def (M : ZFClass.{u}) (x : _root_.ZFSet.{u}) :
    IsInfiniteIn M x = (x ∈ M ∧ ¬ IsFiniteIn M x) := by rfl

@[grind =] theorem isInfiniteIn_iff {x : _root_.ZFSet.{u}} :
    IsInfiniteIn M x ↔ x ∈ M ∧ ¬ IsFiniteIn M x := by rfl

/-- The empty set `∅` is finite in every transitive $\mathrm{ZF}$-model class. -/
theorem IsZFModel.isFiniteIn_empty (hM : M.IsZFModel) : IsFiniteIn M ∅ :=
  ⟨hM.isRudimentaryClosed.empty_mem, 0, ∅, hM.isRudimentaryClosed.empty_mem,
    by simpa using _root_.ZFSet.isZFBijection_empty⟩

/-- Inserting an element `a ∈ M` into an `M`-finite set `x` preserves `IsFiniteIn`. -/
theorem IsZFModel.isFiniteIn_insert (hM : M.IsZFModel) {a x : _root_.ZFSet.{u}}
    (ha : a ∈ M) (hx : IsFiniteIn M x) : IsFiniteIn M (insert a x) := by
  obtain ⟨hxM, n, f, hfM, hf⟩ := hx
  by_cases hax : a ∈ x
  · have hins : insert a x = x := by
      ext z; simp only [_root_.ZFSet.mem_insert_iff]; exact ⟨fun h ↦ h.elim (· ▸ hax) id, Or.inr⟩
    rw [hins]
    exact ⟨hxM, n, f, hfM, hf⟩
  · let N := (n : Ordinal.{u}).toZFSet
    have hsucc : ((n + 1 : ℕ) : Ordinal.{u}).toZFSet = insert N N := by
      rw [Nat.cast_add, Nat.cast_one, Ordinal.toZFSet_add_one]
    let f' := insert (_root_.ZFSet.pair N a) f
    have hf'M : f' ∈ M :=
      IsZFModel.insert_mem hM (IsZFModel.pair_mem hM (IsZFModel.natToZFSet_mem hM n) ha) hfM
    refine ⟨IsZFModel.insert_mem hM ha hxM, n + 1, f', hf'M, ?_⟩
    rw [hsucc]
    refine ⟨⟨fun p hp ↦ ?_, fun u hu ↦ ?_⟩, fun u₁ _ u₂ _ b h1 h2 ↦ ?_, fun b hb ↦ ?_⟩
    · rcases _root_.ZFSet.mem_insert_iff.mp hp with rfl | hpf
      · exact _root_.ZFSet.pair_mem_prod.mpr ⟨_root_.ZFSet.mem_insert _ _,
        _root_.ZFSet.mem_insert _ _⟩
      · obtain ⟨u, hu, b, hb, rfl⟩ := _root_.ZFSet.mem_prod.mp (hf.1.1 hpf)
        exact _root_.ZFSet.pair_mem_prod.mpr
          ⟨_root_.ZFSet.mem_insert_of_mem _ hu, _root_.ZFSet.mem_insert_of_mem _ hb⟩
    · rcases _root_.ZFSet.mem_insert_iff.mp hu with rfl | huN
      · refine ⟨a, _root_.ZFSet.mem_insert _ _, fun b hb ↦ ?_⟩
        rcases _root_.ZFSet.mem_insert_iff.mp hb with hpa | hpf
        · exact (_root_.ZFSet.pair_injective hpa).2
        · exact (_root_.ZFSet.mem_irrefl N (_root_.ZFSet.pair_mem_prod.mp (hf.1.1 hpf)).1).elim
      · obtain ⟨b, hpf, hbuniq⟩ := hf.1.2 u huN
        refine ⟨b, _root_.ZFSet.mem_insert_of_mem _ hpf, fun b' hb' ↦ ?_⟩
        rcases _root_.ZFSet.mem_insert_iff.mp hb' with hpa | hpf'
        · exact (_root_.ZFSet.mem_irrefl N ((_root_.ZFSet.pair_injective hpa).1 ▸ huN)).elim
        · exact hbuniq b' hpf'
    · rcases _root_.ZFSet.mem_insert_iff.mp h1 with hp1 | hp1 <;>
        rcases _root_.ZFSet.mem_insert_iff.mp h2 with hp2 | hp2
      · exact (_root_.ZFSet.pair_injective hp1).1.trans (_root_.ZFSet.pair_injective hp2).1.symm
      · exfalso
        exact hax
          ((_root_.ZFSet.pair_injective hp1).2 ▸ (_root_.ZFSet.pair_mem_prod.mp (hf.1.1 hp2)).2)
      · exfalso
        exact hax
          ((_root_.ZFSet.pair_injective hp2).2 ▸ (_root_.ZFSet.pair_mem_prod.mp (hf.1.1 hp1)).2)
      · exact hf.2.1 u₁ (_root_.ZFSet.pair_mem_prod.mp (hf.1.1 hp1)).1
          u₂ (_root_.ZFSet.pair_mem_prod.mp (hf.1.1 hp2)).1 b hp1 hp2
    · rcases _root_.ZFSet.mem_insert_iff.mp hb with rfl | hbx
      · exact ⟨N, _root_.ZFSet.mem_insert _ _, _root_.ZFSet.mem_insert _ _⟩
      · obtain ⟨u, huN, hpf⟩ := hf.2.2 b hbx
        exact ⟨u, _root_.ZFSet.mem_insert_of_mem _ huN, _root_.ZFSet.mem_insert_of_mem _ hpf⟩

/-- Every singleton `{a}` with `a ∈ M` is finite in `M`. -/
theorem IsZFModel.isFiniteIn_singleton (hM : M.IsZFModel) {a : _root_.ZFSet.{u}} (ha : a ∈ M) :
    IsFiniteIn M {a} :=
  IsZFModel.isFiniteIn_insert hM ha (IsZFModel.isFiniteIn_empty hM)

/-- The first infinite ordinal `(Ordinal.omega0 : Ordinal.{u}).toZFSet` is infinite in every
transitive $\mathrm{ZF}$-model class. -/
theorem IsZFModel.isInfiniteIn_omega0 (hM : M.IsZFModel) :
    IsInfiniteIn M (Ordinal.omega0 : Ordinal.{u}).toZFSet := by
  refine ⟨(IsZFModel.toZFSet_omega0_mem hM), ?_⟩
  rintro ⟨_, n, f, _, hf⟩
  have hcard := _root_.ZFSet.card_eq_of_isZFBijection hf
  rw [Ordinal.card_toZFSet, Ordinal.card_toZFSet, Ordinal.card_nat, Ordinal.card_omega0] at hcard
  exact (Cardinal.natCast_lt_aleph0 (n := n)).ne hcard

/-- Every set that is infinite in `M` is nonempty. -/
theorem IsInfiniteIn.ne_empty {x : _root_.ZFSet.{u}} (hx : IsInfiniteIn M x) : x ≠ ∅ := by
  rintro rfl
  exact hx.2 ⟨hx.1, 0, ∅, hx.1, by simpa using _root_.ZFSet.isZFBijection_empty⟩

/-- Removing any element `a ∈ x` from an `M`-infinite set `x` leaves a nonempty subset belonging
to `(x.powerset.sep (· ∈ M)) \ {∅}`. -/
theorem IsZFModel.sdiff_singleton_ne_empty_of_isInfiniteIn (hM : M.IsZFModel)
    {x a : _root_.ZFSet.{u}} (hx : IsInfiniteIn M x) (ha : a ∈ x) :
    x \ {a} ≠ ∅ ∧ x \ {a} ∈ (x.powerset.sep (· ∈ M)) \ {∅} := by
  have haM : a ∈ M := hM.isTransitiveClass.mem_of_mem hx.1 ha
  have hne : x \ {a} ≠ ∅ := by
    intro hemp
    have hxeq : x = {a} := by
      ext z
      simp only [_root_.ZFSet.mem_singleton]
      refine ⟨fun hzx ↦ ?_, fun hza ↦ hza ▸ ha⟩
      by_contra hza
      have hzs : z ∈ x \ {a} := _root_.ZFSet.mem_sdiff.mpr ⟨hzx, by simp [hza]⟩
      rw [hemp] at hzs
      exact _root_.ZFSet.notMem_empty z hzs
    exact hx.2 (hxeq ▸ IsZFModel.isFiniteIn_singleton hM haM)
  refine ⟨hne, _root_.ZFSet.mem_sdiff.mpr ⟨_root_.ZFSet.mem_sep.mpr ⟨_root_.ZFSet.mem_powerset.mpr
    fun _ hz ↦ (_root_.ZFSet.mem_sdiff.mp hz).1,
    hM.isRudimentaryClosed.sdiff_mem hx.1 (IsZFModel.singleton_mem hM haM)⟩, by simp [hne]⟩⟩

/-- Every set `z ∈ M` is dominated in `M` by some `M`-infinite set `X`. -/
theorem IsZFModel.exists_isInfiniteIn_domIn (hM : M.IsZFModel) {z : _root_.ZFSet.{u}} (hz : z ∈ M) :
    ∃ X : _root_.ZFSet.{u}, IsInfiniteIn M X ∧ DomIn M z X := by
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  let z0 : _root_.ZFSet.{u} := ∅
  let z1 : _root_.ZFSet.{u} := {∅}
  have hz0M : z0 ∈ M := hrud.empty_mem
  have hz1M : z1 ∈ M := IsZFModel.singleton_mem hM hz0M
  let X : _root_.ZFSet.{u} := (z.prod {z0}) ∪ ((Ordinal.omega0 : Ordinal.{u}).toZFSet.prod {z1})
  have hXM : X ∈ M := IsZFModel.union_mem hM (hrud.prod_mem hz (IsZFModel.singleton_mem hM hz0M))
    (hrud.prod_mem (IsZFModel.toZFSet_omega0_mem hM) (IsZFModel.singleton_mem hM hz1M))
  have hInf : IsInfiniteIn M X := by
    refine ⟨hXM, ?_⟩
    rintro ⟨_, n, g, _, hg⟩
    have hcardX : X.card = (n : Cardinal.{u}) := by
      simpa using (_root_.ZFSet.card_eq_of_isZFBijection hg).symm
    let j : ↥(Ordinal.omega0 : Ordinal.{u}).toZFSet → ↥X := fun u ↦
      ⟨_root_.ZFSet.pair u.1 z1, _root_.ZFSet.mem_union.mpr (Or.inr
        (_root_.ZFSet.pair_mem_prod.mpr ⟨u.2, _root_.ZFSet.mem_singleton.mpr rfl⟩))⟩
    have hj : Function.Injective j := fun u₁ u₂ h ↦
      Subtype.ext (_root_.ZFSet.pair_injective (congrArg Subtype.val h)).1
    have hle : (Ordinal.omega0 : Ordinal.{u}).toZFSet.card ≤ X.card := by
      rw [← Cardinal.lift_le.{u + 1},
        ← _root_.ZFSet.cardinalMk_coe_sort, ← _root_.ZFSet.cardinalMk_coe_sort]
      exact Cardinal.mk_le_of_injective hj
    rw [Ordinal.card_toZFSet, Ordinal.card_omega0, hcardX] at hle
    exact (Cardinal.natCast_lt_aleph0 (n := n)).not_ge hle
  let f : _root_.ZFSet.{u} :=
    (z.prod X).sep (fun p ↦ ∃ a ∈ z, p = _root_.ZFSet.pair a (_root_.ZFSet.pair a z0))
  have hfM : f ∈ M := by
    refine (IsClassDefinable.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨fun ⟨a, ha, hp⟩ ↦ ?_, fun ⟨a, q, ha, hq, hp⟩ ↦ ⟨a.1, ha, hp.trans (by rw [hq])⟩⟩
      have haM := htr.mem_of_mem hz ha
      exact ⟨⟨a, haM⟩, ⟨_root_.ZFSet.pair a z0, IsZFModel.pair_mem hM haM hz0M⟩, ha, rfl, hp⟩) <|
      IsClassDefinable.ex (IsClassDefinable.ex
        ((IsClassDefinable.of_mem_const 1 ⟨z, hz⟩).and
          (((((isClassDefinable_isPair htr).relabel ![1, 0, 2]).fix ⟨z0, hz0M⟩).relabel
            ![1, 0]).and ((isClassDefinable_isPair htr).relabel ![1, 0, 2]))))).sep_mem htr
      hM.satisfiesComprehension (hrud.prod_mem hz hXM)
  refine ⟨X, hInf, hz, hXM, f, hfM, ⟨⟨_root_.ZFSet.sep_subset, fun a ha ↦ ?_⟩,
    fun a₁ _ a₂ _ b h1 h2 ↦ ?_⟩⟩
  · have haX : _root_.ZFSet.pair a z0 ∈ X := _root_.ZFSet.mem_union.mpr
      (Or.inl (_root_.ZFSet.pair_mem_prod.mpr ⟨ha, _root_.ZFSet.mem_singleton.mpr rfl⟩))
    refine ⟨_root_.ZFSet.pair a z0,
      _root_.ZFSet.mem_sep.mpr ⟨_root_.ZFSet.pair_mem_prod.mpr ⟨ha, haX⟩, a, ha, rfl⟩,
        fun b hb ↦ ?_⟩
    obtain ⟨_, a', _, hp⟩ := _root_.ZFSet.mem_sep.mp hb
    obtain ⟨h1, h2⟩ := _root_.ZFSet.pair_injective hp
    exact h2.trans (by rw [h1])
  · obtain ⟨_, x₁, _, hp1⟩ := _root_.ZFSet.mem_sep.mp h1
    obtain ⟨_, x₂, _, hp2⟩ := _root_.ZFSet.mem_sep.mp h2
    obtain ⟨hx1, hb1⟩ := _root_.ZFSet.pair_injective hp1
    obtain ⟨hx2, hb2⟩ := _root_.ZFSet.pair_injective hp2
    have hpeq : _root_.ZFSet.pair a₁ z0 = _root_.ZFSet.pair a₂ z0 := by rw [hx1, ← hb1, hb2, ← hx2]
    exact (_root_.ZFSet.pair_injective hpeq).1

private lemma exists_choice_of_nat_bij (hM : M.IsZFModel) :
    ∀ (n : ℕ) {x : _root_.ZFSet.{u}}, x ∈ M → (∅ : _root_.ZFSet.{u}) ∉ x →
      (∃ f ∈ M, _root_.ZFSet.IsZFBijection (n : Ordinal.{u}).toZFSet x f) →
      ∃ c ∈ M, _root_.ZFSet.IsFunc x (_root_.ZFSet.sUnion x) c ∧
        ∀ a ∈ x, ∀ y, _root_.ZFSet.pair a y ∈ c → y ∈ a
  | 0, x, _, _, ⟨f, _, hf⟩ => by
    have hx0 : x = ∅ := by
      ext a
      simp only [_root_.ZFSet.notMem_empty, iff_false]
      intro hax
      obtain ⟨u, hu, _⟩ := hf.2.2 a hax
      simp at hu
    subst hx0
    exact ⟨∅, hM.isRudimentaryClosed.empty_mem,
      ⟨_root_.ZFSet.empty_subset _, fun _ hz ↦ (_root_.ZFSet.notMem_empty _ hz).elim⟩,
      fun _ hz ↦ (_root_.ZFSet.notMem_empty _ hz).elim⟩
  | n + 1, x, hxM, h0, ⟨f, hfM, hf⟩ => by
    let htr := hM.isTransitiveClass
    let hrud := hM.isRudimentaryClosed
    let N := (n : Ordinal.{u}).toZFSet
    have hsucc : ((n + 1 : ℕ) : Ordinal.{u}).toZFSet = insert N N := by
      rw [Nat.cast_add, Nat.cast_one, Ordinal.toZFSet_add_one]
    rw [hsucc] at hf
    obtain ⟨aₙ, hNaₙ, haₙ_uniq⟩ := hf.1.2 N (_root_.ZFSet.mem_insert _ _)
    have haₙx : aₙ ∈ x := (_root_.ZFSet.pair_mem_prod.mp (hf.1.1 hNaₙ)).2
    have haₙM : aₙ ∈ M := htr.mem_of_mem hxM haₙx
    let x' := x \ {aₙ}
    let f' := f \ {_root_.ZFSet.pair N aₙ}
    have hx'M : x' ∈ M := hrud.sdiff_mem hxM (IsZFModel.singleton_mem hM haₙM)
    have hf'M : f' ∈ M :=
      hrud.sdiff_mem hfM
        (IsZFModel.singleton_mem hM (IsZFModel.pair_mem hM (IsZFModel.natToZFSet_mem hM n) haₙM))
    have hf'Bij : _root_.ZFSet.IsZFBijection N x' f' := by
      refine ⟨⟨fun p hp ↦ ?_, fun u hu ↦ ?_⟩, fun u₁ hu₁ u₂ hu₂ b h1 h2 ↦
        hf.2.1 u₁ (_root_.ZFSet.mem_insert_of_mem _ hu₁) u₂ (_root_.ZFSet.mem_insert_of_mem _ hu₂) b
          (_root_.ZFSet.mem_sdiff.mp h1).1 (_root_.ZFSet.mem_sdiff.mp h2).1, fun b hb ↦ ?_⟩
      · obtain ⟨hpf, hpne⟩ := _root_.ZFSet.mem_sdiff.mp hp
        obtain ⟨u, hu, b, hb, rfl⟩ := _root_.ZFSet.mem_prod.mp (hf.1.1 hpf)
        rcases _root_.ZFSet.mem_insert_iff.mp hu with rfl | huN
        · exact (hpne (_root_.ZFSet.mem_singleton.mpr (by rw [haₙ_uniq b hpf]))).elim
        · refine _root_.ZFSet.pair_mem_prod.mpr ⟨huN, _root_.ZFSet.mem_sdiff.mpr ⟨hb, ?_⟩⟩
          rw [_root_.ZFSet.mem_singleton]
          rintro rfl
          have huEq := hf.2.1 u (_root_.ZFSet.mem_insert_of_mem _ huN)
            N (_root_.ZFSet.mem_insert _ _) b hpf hNaₙ
          exact _root_.ZFSet.mem_irrefl N (huEq ▸ huN)
      · obtain ⟨b, hpf, hbuniq⟩ := hf.1.2 u (_root_.ZFSet.mem_insert_of_mem _ hu)
        refine ⟨b, _root_.ZFSet.mem_sdiff.mpr ⟨hpf, ?_⟩,
          fun b' hb' ↦ hbuniq b' (_root_.ZFSet.mem_sdiff.mp hb').1⟩
        rw [_root_.ZFSet.mem_singleton]
        intro hpeq
        exact _root_.ZFSet.mem_irrefl N ((_root_.ZFSet.pair_injective hpeq).1 ▸ hu)
      · obtain ⟨hbx, hbne⟩ := _root_.ZFSet.mem_sdiff.mp hb
        obtain ⟨u, hu, hpf⟩ := hf.2.2 b hbx
        rcases _root_.ZFSet.mem_insert_iff.mp hu with rfl | huN
        · exact (hbne (_root_.ZFSet.mem_singleton.mpr (haₙ_uniq b hpf))).elim
        · exact ⟨u, huN, _root_.ZFSet.mem_sdiff.mpr ⟨hpf, fun hpeq ↦ hbne
            (_root_.ZFSet.mem_singleton.mpr
              (_root_.ZFSet.pair_injective (_root_.ZFSet.mem_singleton.mp hpeq)).2)⟩⟩
    obtain ⟨c', hc'M, hc'F, hc'Mem⟩ := exists_choice_of_nat_bij hM n hx'M
      (fun h ↦ h0 (_root_.ZFSet.mem_sdiff.mp h).1) ⟨f', hf'M, hf'Bij⟩
    have haₙ_ne : aₙ ≠ ∅ := fun h ↦ h0 (h ▸ haₙx)
    obtain ⟨y₀, hy₀⟩ : ∃ y₀ : _root_.ZFSet.{u}, y₀ ∈ aₙ := by
      by_contra! hemp
      exact haₙ_ne (_root_.ZFSet.ext fun z ↦
        ⟨fun hz ↦ (hemp z hz).elim, fun hz ↦ (_root_.ZFSet.notMem_empty z hz).elim⟩)
    have hy₀M : y₀ ∈ M := htr.mem_of_mem haₙM hy₀
    let c := insert (_root_.ZFSet.pair aₙ y₀) c'
    refine ⟨c, IsZFModel.insert_mem hM (IsZFModel.pair_mem hM haₙM hy₀M) hc'M,
      ⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩, fun a _ y hpay ↦ ?_⟩
    · rcases _root_.ZFSet.mem_insert_iff.mp hp with rfl | hpc'
      · exact _root_.ZFSet.pair_mem_prod.mpr ⟨haₙx, _root_.ZFSet.mem_sUnion.mpr ⟨aₙ, haₙx, hy₀⟩⟩
      · obtain ⟨a, ha', y, hy', rfl⟩ := _root_.ZFSet.mem_prod.mp (hc'F.1 hpc')
        obtain ⟨b, hb', hyb⟩ := _root_.ZFSet.mem_sUnion.mp hy'
        exact _root_.ZFSet.pair_mem_prod.mpr ⟨(_root_.ZFSet.mem_sdiff.mp ha').1,
          _root_.ZFSet.mem_sUnion.mpr ⟨b, (_root_.ZFSet.mem_sdiff.mp hb').1, hyb⟩⟩
    · by_cases haEq : a = aₙ
      · subst haEq
        refine ⟨y₀, _root_.ZFSet.mem_insert _ _, fun y hy ↦ ?_⟩
        rcases _root_.ZFSet.mem_insert_iff.mp hy with hpeq | hpc'
        · exact (_root_.ZFSet.pair_injective hpeq).2
        · exfalso
          exact (_root_.ZFSet.mem_sdiff.mp (_root_.ZFSet.pair_mem_prod.mp (hc'F.1 hpc')).1).2
            (_root_.ZFSet.mem_singleton.mpr rfl)
      · have hax' : a ∈ x' :=
        _root_.ZFSet.mem_sdiff.mpr ⟨ha, _root_.ZFSet.mem_singleton.not.mpr haEq⟩
        obtain ⟨y, hpc', hyuniq⟩ := hc'F.2 a hax'
        refine ⟨y, _root_.ZFSet.mem_insert_of_mem _ hpc', fun y' hy' ↦ ?_⟩
        rcases _root_.ZFSet.mem_insert_iff.mp hy' with hpeq | hpc''
        · exact (haEq (_root_.ZFSet.pair_injective hpeq).1).elim
        · exact hyuniq y' hpc''
    · rcases _root_.ZFSet.mem_insert_iff.mp hpay with hpeq | hpc'
      · obtain ⟨rfl, rfl⟩ := _root_.ZFSet.pair_injective hpeq
        exact hy₀
      · exact hc'Mem a (_root_.ZFSet.pair_mem_prod.mp (hc'F.1 hpc')).1 y hpc'

/-- **Unconditional Finite Choice in $\mathrm{ZF}$**: every `M`-finite family `x` with `∅ ∉ x`
admits a choice function `c ∈ M` without assuming `M.SatisfiesChoice`. -/
theorem IsZFModel.exists_choice_of_isFiniteIn (hM : M.IsZFModel) {x : _root_.ZFSet.{u}}
    (hx : IsFiniteIn M x) (h0 : (∅ : _root_.ZFSet.{u}) ∉ x) :
    ∃ c ∈ M, _root_.ZFSet.IsFunc x (_root_.ZFSet.sUnion x) c ∧
      ∀ a ∈ x, ∀ y, _root_.ZFSet.pair a y ∈ c → y ∈ a :=
  exists_choice_of_nat_bij hM hx.2.choose hx.1 h0 hx.2.choose_spec

end FinitenessAndFiniteChoice

/-! ### 4. Countability and the Countable Dichotomy in Transitive ZF Models -/

section Countability

variable {M : ZFClass.{u}}

/-- A set `x` is *countable in `M`* (`PaperLib.ZFClass.IsCountableIn M x`) if `x` is dominated by
`ω` in `M`. -/
def IsCountableIn (M : ZFClass.{u}) (x : _root_.ZFSet.{u}) : Prop :=
  DomIn M x (Ordinal.omega0 : Ordinal.{u}).toZFSet

theorem isCountableIn_def (M : ZFClass.{u}) (x : _root_.ZFSet.{u}) :
    IsCountableIn M x = DomIn M x (Ordinal.omega0 : Ordinal.{u}).toZFSet := by rfl

@[simp, grind =] theorem isCountableIn_iff {x : _root_.ZFSet.{u}} :
    IsCountableIn M x ↔ DomIn M x (Ordinal.omega0 : Ordinal.{u}).toZFSet := by rfl

/-- A set `x` is *countably infinite in `M`* (`PaperLib.ZFClass.IsCountablyInfiniteIn M x`) if
`x ∈ M` and `M` contains a bijection from `(Ordinal.omega0 : Ordinal.{u}).toZFSet` onto `x`. -/
def IsCountablyInfiniteIn (M : ZFClass.{u}) (x : _root_.ZFSet.{u}) : Prop :=
  x ∈ M ∧ ∃ f ∈ M, _root_.ZFSet.IsZFBijection (Ordinal.omega0 : Ordinal.{u}).toZFSet x f

theorem isCountablyInfiniteIn_def (M : ZFClass.{u}) (x : _root_.ZFSet.{u}) :
    IsCountablyInfiniteIn M x =
      (x ∈ M ∧ ∃ f ∈ M, _root_.ZFSet.IsZFBijection (Ordinal.omega0 : Ordinal.{u}).toZFSet x f) := by
  rfl

@[grind =] theorem isCountablyInfiniteIn_iff {x : _root_.ZFSet.{u}} :
    IsCountablyInfiniteIn M x ↔
      x ∈ M ∧ ∃ f ∈ M, _root_.ZFSet.IsZFBijection (Ordinal.omega0 : Ordinal.{u}).toZFSet x f := by
  rfl

/-- Every set that is countably infinite in `M` is countable in `M`. -/
theorem IsZFModel.isCountableIn_of_isCountablyInfiniteIn (hM : M.IsZFModel) {x : _root_.ZFSet.{u}}
    (hx : IsCountablyInfiniteIn M x) : IsCountableIn M x := by
  obtain ⟨hxM, f, hfM, hf⟩ := hx
  exact ⟨hxM, (IsZFModel.toZFSet_omega0_mem hM),
    _root_.ZFSet.zfInv x (Ordinal.omega0 : Ordinal.{u}).toZFSet f,
    PaperLib.ZFSet.zfInv_mem_of_isZFModel hM (IsZFModel.toZFSet_omega0_mem hM) hxM hfM,
    (_root_.ZFSet.zfInv_isZFBijection hf).isZFInjection⟩

/-- Every set that is countably infinite in `M` is infinite in `M`. -/
theorem IsZFModel.isInfiniteIn_of_isCountablyInfiniteIn (hM : M.IsZFModel) {x : _root_.ZFSet.{u}}
    (hx : IsCountablyInfiniteIn M x) : IsInfiniteIn M x := by
  obtain ⟨hxM, f, hfM, hf⟩ := hx
  refine ⟨hxM, ?_⟩
  rintro ⟨_, n, g, hgM, hg⟩
  have hinvM := PaperLib.ZFSet.zfInv_mem_of_isZFModel hM (IsZFModel.toZFSet_omega0_mem hM) hxM hfM
  have hcompM := PaperLib.ZFSet.zfComp_mem_of_isZFModel hM (IsZFModel.natToZFSet_mem hM n)
    (IsZFModel.toZFSet_omega0_mem hM)
    hgM hinvM
  exact (IsZFModel.isInfiniteIn_omega0 hM).2 ⟨(IsZFModel.toZFSet_omega0_mem hM), n, _, hcompM,
    _root_.ZFSet.zfComp_isZFBijection hg (_root_.ZFSet.zfInv_isZFBijection hf)⟩

/-- `(Ordinal.omega0 : Ordinal.{u}).toZFSet` is countably infinite in every transitive
$\mathrm{ZF}$-model class. -/
theorem IsZFModel.isCountablyInfiniteIn_omega0 (hM : M.IsZFModel) :
    IsCountablyInfiniteIn M (Ordinal.omega0 : Ordinal.{u}).toZFSet :=
  ⟨(IsZFModel.toZFSet_omega0_mem hM), _, IsZFModel.idFunc_mem hM (IsZFModel.toZFSet_omega0_mem hM),
    isZFBijection_idFunc (Ordinal.omega0 : Ordinal.{u}).toZFSet⟩

/-- Every `M`-finite set is countable in `M`. -/
theorem IsZFModel.isCountableIn_of_isFiniteIn (hM : M.IsZFModel) {x : _root_.ZFSet.{u}}
    (hx : IsFiniteIn M x) : IsCountableIn M x := by
  obtain ⟨hxM, n, f, hfM, hf⟩ := hx
  have hdom₁ : DomIn M x (n : Ordinal.{u}).toZFSet :=
    ⟨hxM, IsZFModel.natToZFSet_mem hM n, _root_.ZFSet.zfInv x (n : Ordinal.{u}).toZFSet f,
      PaperLib.ZFSet.zfInv_mem_of_isZFModel hM (IsZFModel.natToZFSet_mem hM n) hxM hfM,
      (_root_.ZFSet.zfInv_isZFBijection hf).isZFInjection⟩
  have hdom₂ : DomIn M (n : Ordinal.{u}).toZFSet (Ordinal.omega0 : Ordinal.{u}).toZFSet :=
    IsZFModel.domIn_of_subset hM (IsZFModel.natToZFSet_mem hM n)
      (IsZFModel.toZFSet_omega0_mem hM) fun _ hz ↦
      (_root_.ZFSet.isOrdinal_toZFSet Ordinal.omega0).isTransitive.mem_trans hz
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n))
  exact IsZFModel.domIn_trans hM hdom₁ hdom₂

private def epsRel (A : _root_.ZFSet.{u}) : _root_.ZFSet.{u} :=
  (A.prod A).sep (fun p ↦ ∃ u ∈ A, ∃ v ∈ A, p = _root_.ZFSet.pair u v ∧ u ∈ v)

private lemma pair_mem_epsRel_iff {A u v : _root_.ZFSet.{u}} (hu : u ∈ A) (hv : v ∈ A) :
    _root_.ZFSet.pair u v ∈ epsRel A ↔ u ∈ v := by
  simp only [epsRel, _root_.ZFSet.mem_sep, _root_.ZFSet.pair_mem_prod]
  exact ⟨fun ⟨_, x, _, y, _, hp, hxy⟩ ↦
      let ⟨h1, h2⟩ := _root_.ZFSet.pair_injective hp; h1 ▸ h2 ▸ hxy,
    fun huv ↦ ⟨⟨hu, hv⟩, u, hu, v, hv, rfl, huv⟩⟩

private lemma exists_ordRelIso_of_subset_nat (hM : M.IsZFModel) :
    ∀ (m : ℕ) {T : _root_.ZFSet.{u}}, T ⊆ (m : Ordinal.{u}).toZFSet →
      T ∈ M ∧ ∃ r : ℕ, ∃ g ∈ M, _root_.ZFSet.IsZFOrdRelIso g (r : Ordinal.{u}).toZFSet T (epsRel T)
  | 0, T, hT => by
    have hT0 : T = ∅ := by
      ext z
      exact ⟨fun hz ↦ by simpa using hT hz, fun hz ↦ (_root_.ZFSet.notMem_empty z hz).elim⟩
    subst hT0
    refine ⟨hM.isRudimentaryClosed.empty_mem, 0, ∅, hM.isRudimentaryClosed.empty_mem, ?_⟩
    exact ⟨by simp,
      ⟨_root_.ZFSet.empty_subset _, fun _ hz ↦ by simp at hz⟩,
      fun _ hz ↦ (_root_.ZFSet.notMem_empty _ hz).elim,
      fun _ hz ↦ by simp at hz⟩
  | m + 1, T, hT => by
    let N := (m : Ordinal.{u}).toZFSet
    have hsucc : ((m + 1 : ℕ) : Ordinal.{u}).toZFSet = insert N N := by
      rw [Nat.cast_add, Nat.cast_one, Ordinal.toZFSet_add_one]
    have hT'sub : T \ {N} ⊆ N := fun z hz ↦ by
      obtain ⟨hzT, hzne⟩ := _root_.ZFSet.mem_sdiff.mp hz
      have hzins := hsucc ▸ hT hzT
      exact (_root_.ZFSet.mem_insert_iff.mp hzins).resolve_left
        (_root_.ZFSet.mem_singleton.not.mp hzne)
    obtain ⟨hT'M, r, g', hg'M, hg'⟩ := exists_ordRelIso_of_subset_nat hM m hT'sub
    by_cases hNT : N ∈ T
    · have hTeq : T = insert N (T \ {N}) := by
        ext z; simp only [_root_.ZFSet.mem_insert_iff, _root_.ZFSet.mem_sdiff,
          _root_.ZFSet.mem_singleton]
        exact ⟨fun hz ↦ by by_cases h : z = N <;> simp [h, hz],
          fun h ↦ h.elim (fun e ↦ e ▸ hNT) And.left⟩
      rw [hTeq]
      let R := (r : Ordinal.{u}).toZFSet
      have hrsucc : ((r + 1 : ℕ) : Ordinal.{u}).toZFSet = insert R R := by
        rw [Nat.cast_add, Nat.cast_one, Ordinal.toZFSet_add_one]
      let g := insert (_root_.ZFSet.pair R N) g'
      have hgM : g ∈ M :=
        IsZFModel.insert_mem hM
          (IsZFModel.pair_mem hM (IsZFModel.natToZFSet_mem hM r) (IsZFModel.natToZFSet_mem hM m))
          hg'M
      refine ⟨IsZFModel.insert_mem hM (IsZFModel.natToZFSet_mem hM m) hT'M, r + 1, g, hgM, ?_⟩
      rw [hrsucc]
      refine ⟨hrsucc ▸ _root_.ZFSet.isOrdinal_toZFSet ((r + 1 : ℕ) : Ordinal.{u}),
        ⟨fun p hp ↦ ?_, fun u hu ↦ ?_⟩, fun v hv ↦ ?_,
        fun u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ h1 h2 ↦ ?_⟩
      · rcases _root_.ZFSet.mem_insert_iff.mp hp with rfl | hpg'
        · exact _root_.ZFSet.pair_mem_prod.mpr ⟨_root_.ZFSet.mem_insert _ _,
          _root_.ZFSet.mem_insert _ _⟩
        · obtain ⟨u, hu, v, hv, rfl⟩ := _root_.ZFSet.mem_prod.mp (hg'.2.1.1 hpg')
          exact _root_.ZFSet.pair_mem_prod.mpr
            ⟨_root_.ZFSet.mem_insert_of_mem _ hu, _root_.ZFSet.mem_insert_of_mem _ hv⟩
      · rcases _root_.ZFSet.mem_insert_iff.mp hu with rfl | huR
        · refine ⟨N, _root_.ZFSet.mem_insert _ _, fun v hv ↦ ?_⟩
          rcases _root_.ZFSet.mem_insert_iff.mp hv with hpeq | hpg'
          · exact (_root_.ZFSet.pair_injective hpeq).2
          · exact (_root_.ZFSet.mem_irrefl R
              (_root_.ZFSet.pair_mem_prod.mp (hg'.2.1.1 hpg')).1).elim
        · obtain ⟨v, hpg', hvuniq⟩ := hg'.2.1.2 u huR
          refine ⟨v, _root_.ZFSet.mem_insert_of_mem _ hpg', fun v' hv' ↦ ?_⟩
          rcases _root_.ZFSet.mem_insert_iff.mp hv' with hpeq | hpg''
          · exact (_root_.ZFSet.mem_irrefl R ((_root_.ZFSet.pair_injective hpeq).1 ▸ huR)).elim
          · exact hvuniq v' hpg''
      · rcases _root_.ZFSet.mem_insert_iff.mp hv with rfl | hv'
        · exact ⟨R, _root_.ZFSet.mem_insert _ _, _root_.ZFSet.mem_insert _ _⟩
        · obtain ⟨u, huR, hpg'⟩ := hg'.2.2.1 v hv'
          exact ⟨u, _root_.ZFSet.mem_insert_of_mem _ huR, _root_.ZFSet.mem_insert_of_mem _ hpg'⟩
      · rw [pair_mem_epsRel_iff hv₁ hv₂]
        rcases _root_.ZFSet.mem_insert_iff.mp h1 with hp1 | hp1 <;>
          rcases _root_.ZFSet.mem_insert_iff.mp h2 with hp2 | hp2
        · obtain ⟨rfl, rfl⟩ := _root_.ZFSet.pair_injective hp1
          obtain ⟨rfl, rfl⟩ := _root_.ZFSet.pair_injective hp2
          exact ⟨fun h ↦ (_root_.ZFSet.mem_irrefl _ h).elim,
            fun h ↦ (_root_.ZFSet.mem_irrefl _ h).elim⟩
        · obtain ⟨rfl, rfl⟩ := _root_.ZFSet.pair_injective hp1
          have hu₂R := (_root_.ZFSet.pair_mem_prod.mp (hg'.2.1.1 hp2)).1
          have hv₂N := hT'sub (_root_.ZFSet.pair_mem_prod.mp (hg'.2.1.1 hp2)).2
          exact ⟨fun h ↦ (_root_.ZFSet.mem_asymm hu₂R h).elim,
            fun h ↦ (_root_.ZFSet.mem_asymm hv₂N h).elim⟩
        · obtain ⟨rfl, rfl⟩ := _root_.ZFSet.pair_injective hp2
          exact ⟨fun _ ↦ hT'sub (_root_.ZFSet.pair_mem_prod.mp (hg'.2.1.1 hp1)).2,
            fun _ ↦ (_root_.ZFSet.pair_mem_prod.mp (hg'.2.1.1 hp1)).1⟩
        · have hv₁' := (_root_.ZFSet.pair_mem_prod.mp (hg'.2.1.1 hp1)).2
          have hv₂' := (_root_.ZFSet.pair_mem_prod.mp (hg'.2.1.1 hp2)).2
          exact (hg'.2.2.2 u₁ (_root_.ZFSet.pair_mem_prod.mp (hg'.2.1.1 hp1)).1
            u₂ (_root_.ZFSet.pair_mem_prod.mp (hg'.2.1.1 hp2)).1 v₁ hv₁' v₂ hv₂' hp1 hp2).trans
            (pair_mem_epsRel_iff hv₁' hv₂')
    · have hTeq : T = T \ {N} := by
        ext z; simp only [_root_.ZFSet.mem_sdiff, _root_.ZFSet.mem_singleton]
        exact ⟨fun hz ↦ ⟨hz, fun e ↦ hNT (e ▸ hz)⟩, And.left⟩
      rw [hTeq]
      exact ⟨hT'M, r, g', hg'M, hg'⟩

private lemma epsRel_mem (hM : M.IsZFModel) {A : _root_.ZFSet.{u}} (hAM : A ∈ M)
    : epsRel A ∈ M := by
  let htr := hM.isTransitiveClass
  refine (IsClassDefinable.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun ⟨u, hu, v, hv, hp, huv⟩ ↦
      ⟨⟨u, htr.mem_of_mem hAM hu⟩, ⟨v, htr.mem_of_mem hAM hv⟩, hu, hv, hp, huv⟩,
      fun ⟨u, v, hu, hv, hp, huv⟩ ↦ ⟨u.1, hu, v.1, hv, hp, huv⟩⟩) <|
    IsClassDefinable.ex (IsClassDefinable.ex
      ((IsClassDefinable.of_mem_const 1 ⟨A, hAM⟩).and
        ((IsClassDefinable.of_mem_const 0 ⟨A, hAM⟩).and
          (((isClassDefinable_isPair htr).relabel ![1, 0, 2]).and
            (IsClassDefinable.of_mem 1 0)))))).sep_mem htr
    hM.satisfiesComprehension (hM.isRudimentaryClosed.prod_mem hAM hAM)

private noncomputable def epsOrdIsoGraph (M : ZFClass.{u}) (S : _root_.ZFSet.{u}) : _root_.ZFSet.{u}
    :=
  ((Ordinal.omega0 : Ordinal.{u}).toZFSet.prod S).sep fun p ↦
    ∃ r ∈ (Ordinal.omega0 : Ordinal.{u}).toZFSet, ∃ k ∈ S, ∃ B ∈ M, ∃ R ∈ M, ∃ g ∈ M,
      p = _root_.ZFSet.pair r k ∧ B = S ∩ k ∧ R = epsRel B ∧ _root_.ZFSet.IsZFOrdRelIso g r B R

private lemma epsOrdIsoGraph_mem (hM : M.IsZFModel) {S : _root_.ZFSet.{u}} (hSM : S ∈ M) :
    epsOrdIsoGraph M S ∈ M := by
  let htr := hM.isTransitiveClass
  let ωSet := (Ordinal.omega0 : Ordinal.{u}).toZFSet
  have hωM : ωSet ∈ M := IsZFModel.toZFSet_omega0_mem hM
  have hdefInter : M.IsClassDefinable 2 (fun xs ↦ (xs 1).1 = S ∩ (xs 0).1) :=
    IsClassDefinable.congr (fun xs ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨fun hEq a ↦ by simp [hEq], fun h ↦ _root_.ZFSet.ext fun z ↦ by
        rw [_root_.ZFSet.mem_inter]
        exact ⟨fun hz ↦ (h ⟨z, htr.mem_of_mem (xs 1).2 hz⟩).mp hz,
          fun hz ↦ (h ⟨z, htr.mem_of_mem hSM hz.1⟩).mpr hz⟩⟩) <|
    IsClassDefinable.all ((IsClassDefinable.of_mem 0 2).iff
      ((IsClassDefinable.of_mem_const 0 ⟨S, hSM⟩).and (IsClassDefinable.of_mem 0 1)))
  have hdefEps : M.IsClassDefinable 2 (fun xs ↦ (xs 1).1 = epsRel (xs 0).1) :=
    IsClassDefinable.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨fun hEq a ↦ ?_, fun h ↦ _root_.ZFSet.ext fun z ↦ ?_⟩
      · rw [hEq, epsRel, _root_.ZFSet.mem_sep]
        exact ⟨fun ⟨_, u, hu, v, hv, hp, huv⟩ ↦
          ⟨⟨u, htr.mem_of_mem (xs 0).2 hu⟩, ⟨v, htr.mem_of_mem (xs 0).2 hv⟩, hu, hv, hp, huv⟩,
          fun ⟨u, v, hu, hv, hp, huv⟩ ↦
            ⟨hp ▸ _root_.ZFSet.pair_mem_prod.mpr ⟨hu, hv⟩, u.1, hu, v.1, hv, hp, huv⟩⟩
      · rw [epsRel, _root_.ZFSet.mem_sep]
        refine ⟨fun hz ↦ ?_, fun ⟨_, u, hu, v, hv, hp, huv⟩ ↦ ?_⟩
        · obtain ⟨u, v, hu, hv, hp, huv⟩ := (h ⟨z, htr.mem_of_mem (xs 1).2 hz⟩).mp hz
          exact ⟨by rw [show z = _ from hp]; exact _root_.ZFSet.pair_mem_prod.mpr ⟨hu, hv⟩,
            u.1, hu, v.1, hv, hp, huv⟩
        · subst hp
          have hzM := IsZFModel.pair_mem hM (htr.mem_of_mem (xs 0).2 hu)
            (htr.mem_of_mem (xs 0).2 hv)
          exact (h ⟨_root_.ZFSet.pair u v, hzM⟩).mpr ⟨⟨u, htr.mem_of_mem (xs 0).2 hu⟩,
            ⟨v, htr.mem_of_mem (xs 0).2 hv⟩, hu, hv, rfl, huv⟩) <|
    IsClassDefinable.all ((IsClassDefinable.of_mem 0 2).iff
      (IsClassDefinable.ex (IsClassDefinable.ex
        ((IsClassDefinable.of_mem 1 3).and ((IsClassDefinable.of_mem 0 3).and
          (((isClassDefinable_isPair htr).relabel ![1, 0, 2]).and
            (IsClassDefinable.of_mem 1 0)))))))
  refine (IsClassDefinable.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun ⟨r, hr, k, hk, B, hBM, R, hRM, g, hgM, hp, hB, hR, hg⟩ ↦
      ⟨⟨r, htr.mem_of_mem hωM hr⟩, ⟨k, htr.mem_of_mem hSM hk⟩, ⟨B, hBM⟩, ⟨R, hRM⟩, ⟨g, hgM⟩,
        hr, hk, hp, hB, hR, hg⟩,
      fun ⟨r, k, B, R, g, hr, hk, hp, hB, hR, hg⟩ ↦
        ⟨r.1, hr, k.1, hk, B.1, B.2, R.1, R.2, g.1, g.2, hp, hB, hR, hg⟩⟩) <|
    IsClassDefinable.ex (IsClassDefinable.ex (IsClassDefinable.ex (IsClassDefinable.ex
      (IsClassDefinable.ex ((IsClassDefinable.of_mem_const 4 ⟨ωSet, hωM⟩).and
        ((IsClassDefinable.of_mem_const 3 ⟨S, hSM⟩).and
          (((isClassDefinable_isPair htr).relabel ![4, 3, 5]).and
            ((hdefInter.relabel ![3, 2]).and ((hdefEps.relabel ![2, 1]).and
              ((isClassDefinable_isZFOrdRelIso htr).relabel ![0, 4, 2, 1]))))))))))).sep_mem htr
    hM.satisfiesComprehension (hM.isRudimentaryClosed.prod_mem hωM hSM)

private lemma isFiniteIn_or_isCountablyInfiniteIn_of_subset_omega0 (hM : M.IsZFModel)
    {S : _root_.ZFSet.{u}} (hSM : S ∈ M) (hS : S ⊆ (Ordinal.omega0 : Ordinal.{u}).toZFSet) :
    IsFiniteIn M S ∨ IsCountablyInfiniteIn M S := by
  classical
  let hrud := hM.isRudimentaryClosed
  by_cases hbdd : ∃ m : ℕ, S ⊆ (m : Ordinal.{u}).toZFSet
  · obtain ⟨m, hm⟩ := hbdd
    obtain ⟨_, r, g, hgM, hg⟩ := exists_ordRelIso_of_subset_nat hM m hm
    exact Or.inl ⟨hSM, r, g, hgM, hg.isZFBijection⟩
  · push Not at hbdd
    have hexSeg : ∀ m : ℕ, ∃! r : ℕ, ∃ g ∈ M,
        _root_.ZFSet.IsZFOrdRelIso g (r : Ordinal.{u}).toZFSet
          (S ∩ (m : Ordinal.{u}).toZFSet) (epsRel (S ∩ (m : Ordinal.{u}).toZFSet)) := fun m ↦ by
      obtain ⟨_, r, g, hgM, hg⟩ := exists_ordRelIso_of_subset_nat hM m
        (fun _ hz ↦ (_root_.ZFSet.mem_inter.mp hz).2)
      exact ⟨r, ⟨g, hgM, hg⟩, fun _ ⟨_, _, hg'⟩ ↦
        Nat.cast_injective (Ordinal.toZFSet_injective (hg'.unique hg).1)⟩
    let cnt : ℕ → ℕ := fun m ↦ (hexSeg m).choose
    have hcnt_spec (m : ℕ) : ∃ g ∈ M, _root_.ZFSet.IsZFOrdRelIso g (cnt m : Ordinal.{u}).toZFSet
        (S ∩ (m : Ordinal.{u}).toZFSet) (epsRel (S ∩ (m : Ordinal.{u}).toZFSet)) :=
      (hexSeg m).choose_spec.1
    have hcnt_eq {m r : ℕ} {g : _root_.ZFSet.{u}}
      (hg : _root_.ZFSet.IsZFOrdRelIso g (r : Ordinal.{u}).toZFSet
        (S ∩ (m : Ordinal.{u}).toZFSet) (epsRel (S ∩ (m : Ordinal.{u}).toZFSet))) :
        r = cnt m :=
      let ⟨_, _, hg₀⟩ := hcnt_spec m
      Nat.cast_injective (Ordinal.toZFSet_injective (hg.unique hg₀).1)
    have hcnt_zero : cnt 0 = 0 := by
      have h0eq : S ∩ ((0 : ℕ) : Ordinal.{u}).toZFSet = ∅ := by ext z; simp
      obtain ⟨g₀, _, hg₀⟩ := hcnt_spec 0
      have hcard := _root_.ZFSet.card_eq_of_isZFBijection hg₀.isZFBijection
      rw [h0eq] at hcard; simpa using hcard
    have hcnt_succ (m : ℕ) :
        ((m : Ordinal.{u}).toZFSet ∈ S → cnt (m + 1) = cnt m + 1) ∧
        ((m : Ordinal.{u}).toZFSet ∉ S → cnt (m + 1) = cnt m) := by
      let N := (m : Ordinal.{u}).toZFSet
      have hsucc : ((m + 1 : ℕ) : Ordinal.{u}).toZFSet = insert N N := by
        rw [Nat.cast_add, Nat.cast_one, Ordinal.toZFSet_add_one]
      refine ⟨fun hmS ↦ ?_, fun hmS ↦ ?_⟩
      · have hint : S ∩ ((m + 1 : ℕ) : Ordinal.{u}).toZFSet = insert N (S ∩ N) := by
          rw [hsucc]; ext z; simp only [_root_.ZFSet.mem_inter, _root_.ZFSet.mem_insert_iff]
          refine ⟨fun ⟨hzS, hz⟩ ↦ hz.elim Or.inl fun hzN ↦ Or.inr ⟨hzS, hzN⟩, ?_⟩
          rintro (rfl | ⟨hzS, hzN⟩); exacts [⟨hmS, Or.inl rfl⟩, ⟨hzS, Or.inr hzN⟩]
        obtain ⟨g₀, _, hg₀⟩ := hcnt_spec m; obtain ⟨g₁, _, hg₁⟩ := hcnt_spec (m + 1)
        have hc₀ := _root_.ZFSet.card_eq_of_isZFBijection hg₀.isZFBijection
        have hc₁ := _root_.ZFSet.card_eq_of_isZFBijection hg₁.isZFBijection
        have hcard_ins : (insert N (S ∩ N)).card = (S ∩ N).card + 1 := by
          apply Cardinal.lift_injective.{u + 1, u}
          rw [Cardinal.lift_add, Cardinal.lift_one, ← _root_.ZFSet.cardinalMk_coe_sort,
            ← _root_.ZFSet.cardinalMk_coe_sort]
          have e : ↥(insert N (S ∩ N)) ≃ Option ↥(S ∩ N) :=
            ⟨fun u ↦ if hu : u.1 = N then none else
                some ⟨u.1, (_root_.ZFSet.mem_insert_iff.mp u.2).resolve_left hu⟩,
              fun o ↦ o.elim ⟨N, _root_.ZFSet.mem_insert _ _⟩
                fun u ↦ ⟨u.1, _root_.ZFSet.mem_insert_of_mem _ u.2⟩,
              fun u ↦ by dsimp only; split_ifs with hu; exacts [Subtype.ext hu.symm, rfl],
              fun o ↦ by
                cases o with
                | none => simp
                | some u =>
                  have hne : u.1 ≠ N := fun h ↦ by
                    have huN := (_root_.ZFSet.mem_inter.mp u.2).2; rw [h] at huN
                    exact _root_.ZFSet.mem_irrefl N huN
                  simp [hne]⟩
          rw [Cardinal.mk_congr e, Cardinal.mk_option]
        rw [hint, hcard_ins, ← hc₀, Ordinal.card_toZFSet, Ordinal.card_toZFSet,
          Ordinal.card_nat, Ordinal.card_nat] at hc₁
        exact_mod_cast hc₁
      · have hint : S ∩ ((m + 1 : ℕ) : Ordinal.{u}).toZFSet = S ∩ N := by
          rw [hsucc]; ext z; simp only [_root_.ZFSet.mem_inter, _root_.ZFSet.mem_insert_iff]
          refine ⟨fun ⟨hzS, hz⟩ ↦ ⟨hzS, hz.resolve_left fun e ↦ ?_⟩,
            fun ⟨hzS, hzN⟩ ↦ ⟨hzS, Or.inr hzN⟩⟩
          change N ∉ S at hmS; exact hmS (e ▸ hzS)
        obtain ⟨g₁, _, hg₁⟩ := hcnt_spec (m + 1); rw [hint] at hg₁; exact hcnt_eq hg₁
    have hcnt_mono : Monotone cnt := monotone_nat_of_le_succ fun m ↦ by
      by_cases hm : (m : Ordinal.{u}).toZFSet ∈ S
      · rw [(hcnt_succ m).1 hm]; omega
      · rw [(hcnt_succ m).2 hm]
    have hcnt_unbdd : ∀ n : ℕ, ∃ m : ℕ, n < cnt m := fun n ↦ by
      by_contra! hall
      have hmax : ∃ m₀ : ℕ, ∀ m ≥ m₀, cnt m = cnt m₀ := by
        by_contra! hstep
        have hgrow : ∀ k : ℕ, ∃ m : ℕ, k ≤ cnt m := fun k ↦ by
          induction k with
          | zero => exact ⟨0, Nat.zero_le _⟩
          | succ k ih =>
            obtain ⟨m₁, hm₁⟩ := ih; obtain ⟨m₂, hm₂_ge, hm₂_ne⟩ := hstep m₁
            exact ⟨m₂, Nat.succ_le_of_lt
              (lt_of_le_of_lt hm₁ (lt_of_le_of_ne (hcnt_mono hm₂_ge) hm₂_ne.symm))⟩
        obtain ⟨m, hm⟩ := hgrow (n + 1); exact absurd (hall m) (by omega)
      obtain ⟨m₀, hm₀⟩ := hmax; refine hbdd m₀ fun z hzS ↦ ?_
      obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hS hzS)
      obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp ho; by_contra hnotlt
      have hm_ge : m₀ ≤ m := not_lt.mp fun hlt ↦
        hnotlt (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr hlt))
      have h1 := hm₀ m hm_ge; have h2 := hm₀ (m + 1) (by omega); have h3 := (hcnt_succ m).1 hzS
      omega
    have hcnt_surj : ∀ n : ℕ, ∃ m : ℕ, (m : Ordinal.{u}).toZFSet ∈ S ∧ cnt m = n := fun n ↦ by
      let hex : ∃ m : ℕ, n < cnt (m + 1) :=
        let ⟨m, hm⟩ := hcnt_unbdd n; ⟨m, lt_of_lt_of_le hm (hcnt_mono (Nat.le_succ m))⟩
      let m := Nat.find hex
      have hm_gt : n < cnt (m + 1) := Nat.find_spec hex
      have hm_le : cnt m ≤ n := by
        rcases eq_or_ne m 0 with hm0 | hm0
        · rw [hm0, hcnt_zero]; exact Nat.zero_le n
        · rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)]
          exact not_lt.mp (Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.one_pos))
      have hmS : (m : Ordinal.{u}).toZFSet ∈ S := by
        by_contra hmnot; rw [(hcnt_succ m).2 hmnot] at hm_gt; omega
      rw [(hcnt_succ m).1 hmS] at hm_gt; exact ⟨m, hmS, by omega⟩
    let h := epsOrdIsoGraph M S
    have hhM : h ∈ M := epsOrdIsoGraph_mem hM hSM
    have hmem_iff : ∀ (n m : ℕ),
      _root_.ZFSet.pair (n : Ordinal.{u}).toZFSet (m : Ordinal.{u}).toZFSet ∈ h
        ↔ (m : Ordinal.{u}).toZFSet ∈ S ∧ cnt m = n := fun n m ↦ by
      simp only [h, epsOrdIsoGraph, _root_.ZFSet.mem_sep, _root_.ZFSet.pair_mem_prod]
      refine ⟨fun ⟨⟨_, hmS⟩, r, _, k, _, B, _, R, _, g, _, hp, hB, hR, hg⟩ ↦ ?_,
        fun ⟨hmS, hcnt⟩ ↦ ?_⟩
      · obtain ⟨hr, hk⟩ := _root_.ZFSet.pair_injective hp; subst hr; subst hk; subst hB; subst hR
        exact ⟨hmS, (hcnt_eq hg).symm⟩
      · rcases hcnt with rfl; obtain ⟨g, hgM, hg⟩ := hcnt_spec m
        have hBM : S ∩ (m : Ordinal.{u}).toZFSet ∈ M :=
          hrud.inter_mem hSM (IsZFModel.natToZFSet_mem hM m)
        exact ⟨⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 (cnt m)), hmS⟩,
          _, Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 (cnt m)),
          _, hmS, _, hBM, _, epsRel_mem hM hBM, g, hgM, rfl, rfl, rfl, hg⟩
    have hcnt_strict : ∀ {m₁ m₂ : ℕ}, (m₁ : Ordinal.{u}).toZFSet ∈ S → m₁ < m₂ → cnt m₁ < cnt m₂ :=
      fun {m₁ m₂} hm₁S hlt ↦ lt_of_lt_of_le (by rw [(hcnt_succ m₁).1 hm₁S]; omega)
        (hcnt_mono (Nat.succ_le_of_lt hlt))
    refine Or.inr ⟨hSM, h, hhM, ⟨⟨_root_.ZFSet.sep_subset, fun u hu ↦ ?_⟩,
      fun u₁ hu₁ u₂ hu₂ v h1 h2 ↦ ?_, fun v hv ↦ ?_⟩⟩
    · obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu
      obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ho
      obtain ⟨m, hmS, hcnt⟩ := hcnt_surj n
      refine ⟨(m : Ordinal.{u}).toZFSet, (hmem_iff n m).mpr ⟨hmS, hcnt⟩, fun v hv ↦ ?_⟩
      have hvS := (_root_.ZFSet.pair_mem_prod.mp (_root_.ZFSet.sep_subset hv)).2
      obtain ⟨o', ho', rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hS hvS)
      obtain ⟨m', rfl⟩ := Ordinal.lt_omega0.mp ho'
      obtain ⟨hm'S, hcnt'⟩ := (hmem_iff n m').mp hv
      rcases lt_trichotomy m' m with hlt | rfl | hgt
      · exact absurd (hcnt_strict hm'S hlt) (by omega)
      · rfl
      · exact absurd (hcnt_strict hmS hgt) (by omega)
    · obtain ⟨o₁, ho₁, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu₁
      obtain ⟨n₁, rfl⟩ := Ordinal.lt_omega0.mp ho₁
      obtain ⟨o₂, ho₂, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu₂
      obtain ⟨n₂, rfl⟩ := Ordinal.lt_omega0.mp ho₂
      have hvS := (_root_.ZFSet.pair_mem_prod.mp (_root_.ZFSet.sep_subset h1)).2
      obtain ⟨o', ho', rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hS hvS)
      obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp ho'
      rw [← ((hmem_iff n₁ m).mp h1).2, ← ((hmem_iff n₂ m).mp h2).2]
    · obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (hS hv)
      obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp ho
      exact ⟨(cnt m : Ordinal.{u}).toZFSet,
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 (cnt m)),
        (hmem_iff (cnt m) m).mpr ⟨hv, rfl⟩⟩

/-- **Countable Dichotomy in $\mathrm{ZF}$**: over any transitive $\mathrm{ZF}$-model class `M`, a
set `x` is countable in `M` if and only if `x` is either finite in `M` or countably infinite in
`M`. -/
theorem IsZFModel.isCountableIn_iff_isFiniteIn_or_isCountablyInfiniteIn (hM : M.IsZFModel)
    {x : _root_.ZFSet.{u}} :
    IsCountableIn M x ↔ IsFiniteIn M x ∨ IsCountablyInfiniteIn M x := by
  refine ⟨fun ⟨hxM, _, f, hfM, hf⟩ ↦ ?_, fun h ↦
    h.elim (IsZFModel.isCountableIn_of_isFiniteIn hM)
      (IsZFModel.isCountableIn_of_isCountablyInfiniteIn hM)⟩
  let htr := hM.isTransitiveClass
  let ωSet := (Ordinal.omega0 : Ordinal.{u}).toZFSet
  let S := ωSet.sep (fun k ↦ ∃ a ∈ x, _root_.ZFSet.pair a k ∈ f)
  have hSM : S ∈ M := by
    refine (IsClassDefinable.congr (fun xs ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨fun ⟨a, ha, hp⟩ ↦ ⟨⟨a, htr.mem_of_mem hxM ha⟩, ha, hp⟩,
        fun ⟨a, ha, hp⟩ ↦ ⟨a.1, ha, hp⟩⟩) <|
      IsClassDefinable.ex ((IsClassDefinable.of_mem_const 0 ⟨x, hxM⟩).and
        (isClassDefinable_pairMem_const htr ⟨f, hfM⟩ 0 1))).sep_mem htr
      hM.satisfiesComprehension (IsZFModel.toZFSet_omega0_mem hM)
  have hfBij : _root_.ZFSet.IsZFBijection x S f :=
    ⟨⟨fun p hp ↦ let ⟨a, ha, k, hk, hpeq⟩ := _root_.ZFSet.mem_prod.mp (hf.1.1 hp)
        hpeq ▸ _root_.ZFSet.pair_mem_prod.mpr ⟨ha, _root_.ZFSet.mem_sep.mpr ⟨hk, a, ha, hpeq ▸ hp⟩⟩,
          hf.1.2⟩,
      hf.2, fun k hk ↦ (_root_.ZFSet.mem_sep.mp hk).2⟩
  have hinvM := PaperLib.ZFSet.zfInv_mem_of_isZFModel hM hxM hSM hfM
  have hinvBij := _root_.ZFSet.zfInv_isZFBijection hfBij
  rcases isFiniteIn_or_isCountablyInfiniteIn_of_subset_omega0 hM hSM _root_.ZFSet.sep_subset with
    ⟨_, r, g, hgM, hg⟩ | ⟨_, g, hgM, hg⟩
  · exact Or.inl ⟨hxM, r,
    _root_.ZFSet.zfComp (r : Ordinal.{u}).toZFSet x g (_root_.ZFSet.zfInv S x f),
      PaperLib.ZFSet.zfComp_mem_of_isZFModel hM (IsZFModel.natToZFSet_mem hM r) hxM hgM hinvM,
      _root_.ZFSet.zfComp_isZFBijection hg hinvBij⟩
  · exact Or.inr ⟨hxM, _root_.ZFSet.zfComp ωSet x g (_root_.ZFSet.zfInv S x f),
      PaperLib.ZFSet.zfComp_mem_of_isZFModel hM (IsZFModel.toZFSet_omega0_mem hM) hxM hgM hinvM,
      _root_.ZFSet.zfComp_isZFBijection hg hinvBij⟩

end Countability

end PaperLib.ZFClass
