module

public import PaperLib.SetTheory.ZFC.ChoicePrinciples.Basic
public import PaperLib.SetTheory.FineStructureDeterminacy.ProjectiveGames

/-!
# Countable Choice, Choice Equivalences, the $\mathrm{AC} \Rightarrow \mathrm{DC} \Rightarrow
\mathrm{AC}_\omega$ Hierarchy, and Class Separations

Relativized Axiom of Countable Choice (`PaperLib.ZFClass.SatisfiesCountableChoice`), equivalences
of full Choice and Countable Choice inside arbitrary transitive $\mathrm{ZF}$-model classes, the
classical implication chain $\mathrm{AC} \Rightarrow \mathrm{DC} \Rightarrow \mathrm{AC}_\omega$,
ambient validity on `Set.univ`, and explicit class separation counterexamples (under standard
Lean axioms):

1. **Relativized Countable Choice and choice equivalences (`PaperLib.ZFClass`)**:
   - `PaperLib.ZFClass.SatisfiesCountableChoice` (Howard & Rubin 1998, Form 8),
     `PaperLib.ZFClass.satisfiesCountableChoice_def`, and
     `PaperLib.ZFClass.satisfiesCountableChoice_iff`.
   - `PaperLib.ZFClass.IsZFModel.satisfiesChoice_iff_forall_rel_exists_func` (relational
     uniformization; Moore 1982, p. 131).
   - `PaperLib.ZFClass.IsZFModel.satisfiesChoice_iff_forall_infinite_powerset_choice` (universal
     choice on nonempty $M$-subsets of $M$-infinite sets; da Silva 2020).
   - `PaperLib.ZFClass.IsZFModel.satisfiesCountableChoice_iff_countablyInfinite` and
     `PaperLib.ZFClass.IsZFModel.satisfiesCountableChoice_iff_omegaSeq`.
2. **The choice hierarchy ($\mathrm{AC} \Rightarrow \mathrm{DC} \Rightarrow \mathrm{AC}_\omega$)**:
   - `PaperLib.ZFClass.IsZFModel.satisfiesDependentChoices_of_satisfiesChoice`.
   - `PaperLib.ZFClass.IsZFModel.satisfiesCountableChoice_of_satisfiesDependentChoices`.
   - `PaperLib.ZFClass.IsZFModel.satisfiesCountableChoice_of_satisfiesChoice`.
   - `PaperLib.ZFClass.satisfiesCountableChoice_univ`.
3. **Explicit class separation counterexamples**:
   - `PaperLib.ZFClass.exists_isTransitiveClass_not_satisfiesCountableChoice`: explicit transitive
     class containing `ω` that fails `PaperLib.ZFClass.SatisfiesCountableChoice`.
   - `PaperLib.ZFClass.satisfiesCountableChoice_vonNeumann_omega0`: vacuous validity of
     `PaperLib.ZFClass.SatisfiesCountableChoice` at $V_\omega$, separating class-level
     $\mathrm{AC}_\omega$ from $\mathrm{DC}$.

## Main definitions

* `PaperLib.ZFClass.SatisfiesCountableChoice`: relativized Axiom of Countable Choice
  ($\mathrm{AC}_\omega$) inside a class `M : ZFClass.{u}`.

## Main results

* `PaperLib.ZFClass.satisfiesCountableChoice_def`,
  `PaperLib.ZFClass.satisfiesCountableChoice_iff`.
* `PaperLib.ZFClass.IsZFModel.satisfiesChoice_iff_forall_rel_exists_func`,
  `PaperLib.ZFClass.IsZFModel.satisfiesChoice_iff_forall_infinite_powerset_choice`,
  `PaperLib.ZFClass.IsZFModel.satisfiesCountableChoice_iff_countablyInfinite`,
  `PaperLib.ZFClass.IsZFModel.satisfiesCountableChoice_iff_omegaSeq`.
* `PaperLib.ZFClass.IsZFModel.satisfiesDependentChoices_of_satisfiesChoice`,
  `PaperLib.ZFClass.IsZFModel.satisfiesCountableChoice_of_satisfiesDependentChoices`,
  `PaperLib.ZFClass.IsZFModel.satisfiesCountableChoice_of_satisfiesChoice`,
  `PaperLib.ZFClass.satisfiesCountableChoice_univ`.
* `PaperLib.ZFClass.exists_isTransitiveClass_not_satisfiesCountableChoice`,
  `PaperLib.ZFClass.satisfiesCountableChoice_vonNeumann_omega0`.

## References

* P. Howard and J. E. Rubin, *Consequences of the Axiom of Choice*, Mathematical Surveys and
  Monographs, vol. 59, American Mathematical Society, 1998, DOI `10.1090/surv/059`.
* G. H. Moore, *Zermelo's Axiom of Choice: Its Origins, Development, and Influence*, Studies in
  the History of Mathematics and Physical Sciences, vol. 8, Springer-Verlag, New York, 1982,
  DOI `10.1007/978-1-4613-9478-5`.
* H. Herrlich, *Axiom of Choice*, Lecture Notes in Mathematics, vol. 1876, Springer-Verlag,
  Berlin, 2006, DOI `10.1007/11601562`.
* P. Bernays, *A system of axiomatic set theory—Part III. Infinity and enumerability. Analysis*,
  *Journal of Symbolic Logic* **7** (1942), 65–89, DOI `10.2307/2266303`.
-/

public section

universe u

open Cardinal Ordinal

namespace PaperLib.ZFClass

open _root_.ZFClass

section PrivateHelpers

private lemma exists_mem_of_ne_empty {a : _root_.ZFSet.{u}} (h : a ≠ ∅) : ∃ y, y ∈ a := by
  by_contra! hemp
  exact h (_root_.ZFSet.ext fun z ↦
    ⟨fun hz ↦ (hemp z hz).elim, fun hz ↦ (_root_.ZFSet.notMem_empty z hz).elim⟩)

private lemma natToZF_mem_omega0 (n : ℕ) :
    (n : Ordinal.{u}).toZFSet ∈ (Ordinal.omega0 : Ordinal.{u}).toZFSet :=
  Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)

private lemma exists_nat_of_mem_omega0 {u : _root_.ZFSet.{u}}
    (hu : u ∈ (Ordinal.omega0 : Ordinal.{u}).toZFSet) :
    ∃ n : ℕ, u = (n : Ordinal.{u}).toZFSet := by
  obtain ⟨o, ho, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hu
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ho
  exact ⟨n, rfl⟩

private lemma natToZF_inj {m n : ℕ}
    (h : (m : Ordinal.{u}).toZFSet = (n : Ordinal.{u}).toZFSet) : m = n :=
  Nat.cast_injective (Ordinal.toZFSet_injective h)

private lemma natToZF_succ (n : ℕ) :
    ((n + 1 : ℕ) : Ordinal.{u}).toZFSet =
      insert (n : Ordinal.{u}).toZFSet (n : Ordinal.{u}).toZFSet := by
  rw [Nat.cast_add, Nat.cast_one, Ordinal.toZFSet_add_one]

private lemma isClassDefinable_ex_mem {M : ZFClass.{u}} {n : ℕ}
    {B : _root_.ZFSet.{u}} (hBM : B ∈ M) {R : (Fin (n + 1) → M) → Prop}
    (hR : M.IsClassDefinable (n + 1) R) :
    M.IsClassDefinable n (fun xs ↦ ∃ b : M, b.1 ∈ B ∧ R (Matrix.vecCons b xs)) :=
  IsClassDefinable.ex ((IsClassDefinable.of_mem_const 0 ⟨B, hBM⟩).and hR)

private lemma isFunc_insert_ord {N B b g : _root_.ZFSet.{u}} (hb : b ∈ B)
    (hg : _root_.ZFSet.IsFunc N B g) :
    _root_.ZFSet.IsFunc (insert N N) B (insert (_root_.ZFSet.pair N b) g) := by
  refine ⟨fun p hp ↦ ?_, fun u hu ↦ ?_⟩
  · rcases _root_.ZFSet.mem_insert_iff.mp hp with rfl | hpg
    · exact _root_.ZFSet.pair_mem_prod.mpr ⟨_root_.ZFSet.mem_insert _ _, hb⟩
    · obtain ⟨u, hu, y, hy, rfl⟩ := _root_.ZFSet.mem_prod.mp (hg.1 hpg)
      exact _root_.ZFSet.pair_mem_prod.mpr ⟨_root_.ZFSet.mem_insert_of_mem _ hu, hy⟩
  · rcases _root_.ZFSet.mem_insert_iff.mp hu with rfl | huN
    · refine ⟨b, _root_.ZFSet.mem_insert _ _, fun y hy ↦
        (_root_.ZFSet.mem_insert_iff.mp hy).elim
          (fun hpeq ↦ (_root_.ZFSet.pair_injective hpeq).2)
          (fun hpg ↦
            (_root_.ZFSet.mem_irrefl u (_root_.ZFSet.pair_mem_prod.mp (hg.1 hpg)).1).elim)⟩
    · obtain ⟨y, hpg, hyuniq⟩ := hg.2 u huN
      refine ⟨y, _root_.ZFSet.mem_insert_of_mem _ hpg, fun y' hy' ↦
        (_root_.ZFSet.mem_insert_iff.mp hy').elim
          (fun hpeq ↦ (_root_.ZFSet.mem_irrefl N
            ((_root_.ZFSet.pair_injective hpeq).1 ▸ huN)).elim)
          (hyuniq y')⟩

private lemma zfComp_isFunc {A B C f g : _root_.ZFSet.{u}}
    (hf : _root_.ZFSet.IsFunc A B f) (hg : _root_.ZFSet.IsFunc B C g) :
    _root_.ZFSet.IsFunc A C (_root_.ZFSet.zfComp A C f g) := by
  refine ⟨fun p hp ↦ (_root_.ZFSet.mem_sep.mp hp).1, fun a ha ↦ ?_⟩
  obtain ⟨b, hab, _⟩ := hf.2 a ha
  have hbB := (_root_.ZFSet.pair_mem_prod.mp (hf.1 hab)).2
  obtain ⟨c, hbc, _⟩ := hg.2 b hbB
  refine ⟨c, _root_.ZFSet.mem_sep.mpr ⟨_root_.ZFSet.pair_mem_prod.mpr ⟨ha,
    (_root_.ZFSet.pair_mem_prod.mp (hg.1 hbc)).2⟩, a, b, c, rfl, hab, hbc⟩, fun c' hc' ↦ ?_⟩
  obtain ⟨_, _, b', _, hpEq, h1, h2⟩ := _root_.ZFSet.mem_sep.mp hc'
  obtain ⟨rfl, rfl⟩ := _root_.ZFSet.pair_injective hpEq
  exact (hg.2 b hbB).unique (((hf.2 a ha).unique h1 hab) ▸ h2) hbc

end PrivateHelpers

/-! ### 1. Relativized Axiom of Countable Choice and Equivalences of $\mathrm{AC}$ and
$\mathrm{AC}_\omega$ -/

section Equivalences

variable {M : ZFClass.{u}}

/-- A class `M : ZFClass.{u}` satisfies the *Axiom of Countable Choice* ($\mathrm{AC}_\omega$;
Howard & Rubin 1998, Form 8) if every `M`-countable family `x ∈ M` with `∅ ∉ x` admits a choice
function `c ∈ M` into `_root_.ZFSet.sUnion x`. -/
def SatisfiesCountableChoice (M : ZFClass.{u}) : Prop :=
  ∀ x ∈ M, IsCountableIn M x → (∅ : _root_.ZFSet.{u}) ∉ x →
    ∃ c ∈ M, _root_.ZFSet.IsFunc x (_root_.ZFSet.sUnion x) c ∧
      ∀ a ∈ x, ∀ y, _root_.ZFSet.pair a y ∈ c → y ∈ a

theorem satisfiesCountableChoice_def (M : ZFClass.{u}) :
    SatisfiesCountableChoice M =
      (∀ x ∈ M, IsCountableIn M x → (∅ : _root_.ZFSet.{u}) ∉ x →
        ∃ c ∈ M, _root_.ZFSet.IsFunc x (_root_.ZFSet.sUnion x) c ∧
          ∀ a ∈ x, ∀ y, _root_.ZFSet.pair a y ∈ c → y ∈ a) := by
  rfl

@[grind =] theorem satisfiesCountableChoice_iff :
    SatisfiesCountableChoice M ↔
      ∀ x ∈ M, IsCountableIn M x → (∅ : _root_.ZFSet.{u}) ∉ x →
        ∃ c ∈ M, _root_.ZFSet.IsFunc x (_root_.ZFSet.sUnion x) c ∧
          ∀ a ∈ x, ∀ y, _root_.ZFSet.pair a y ∈ c → y ∈ a := by
  rfl

private lemma relFiberFamily_mem (hM : M.IsZFModel) {I S R : _root_.ZFSet.{u}}
    (hIM : I ∈ M) (hSM : S ∈ M) (hRM : R ∈ M) :
    (R.powerset.sep (· ∈ M)).sep (fun A ↦ ∃ z ∈ I, ∀ p, p ∈ A ↔
      p ∈ R ∧ ∃ s ∈ S, p = _root_.ZFSet.pair z s) ∈ M := by
  let htr := hM.isTransitiveClass
  refine (IsClassDefinable.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine ⟨fun ⟨z, hz, hEq⟩ ↦ ⟨⟨z, htr.mem_of_mem hIM hz⟩, hz, fun p ↦ ?_⟩,
      fun ⟨z, hz, hEq⟩ ↦ ⟨z.1, hz, fun p ↦ ?_⟩⟩
    · rw [hEq p.1]
      exact and_congr_right fun _ ↦
        ⟨fun ⟨s, hs, hp⟩ ↦ ⟨⟨s, htr.mem_of_mem hSM hs⟩, hs, hp⟩, fun ⟨s, hs, hp⟩ ↦ ⟨s.1, hs, hp⟩⟩
    · exact ⟨fun hpA ↦ let ⟨hpR, s, hs, hp⟩ := (hEq ⟨p, htr.mem_of_mem (xs 0).2 hpA⟩).mp hpA
        ⟨hpR, s.1, hs, hp⟩, fun ⟨hpR, s, hs, hp⟩ ↦
        (hEq ⟨p, htr.mem_of_mem hRM hpR⟩).mpr ⟨hpR, ⟨s, htr.mem_of_mem hSM hs⟩, hs, hp⟩⟩) <|
    isClassDefinable_ex_mem hIM (IsClassDefinable.all ((IsClassDefinable.of_mem 0 2).iff
      ((IsClassDefinable.of_mem_const 0 ⟨R, hRM⟩).and
        (isClassDefinable_ex_mem hSM ((isClassDefinable_isPair htr).relabel ![2, 0, 1])))))).sep_mem
    htr hM.satisfiesComprehension (IsZFModel.powerset_sep_mem hM hRM)

/-- **Relational Uniformization Equivalence for $\mathrm{AC}$** (Moore 1982, p. 131): over any
transitive $\mathrm{ZF}$-model class `M`, `M.SatisfiesChoice` holds if and only if every left-total
relation `R ⊆ I.prod S` in `M` contains the graph of a function `f : I → S` in `M`. -/
theorem IsZFModel.satisfiesChoice_iff_forall_rel_exists_func (hM : M.IsZFModel) :
    M.SatisfiesChoice ↔
      ∀ I ∈ M, ∀ S ∈ M, ∀ R ∈ M, R ⊆ I.prod S →
        (∀ z ∈ I, ∃ s ∈ S, _root_.ZFSet.pair z s ∈ R) →
        ∃ f ∈ M, _root_.ZFSet.IsFunc I S f ∧ f ⊆ R := by
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  refine ⟨fun hAC I hIM S hSM R hRM hRsub htot ↦ ?_, fun hrel x hxM h0 ↦ ?_⟩
  · let F := (R.powerset.sep (· ∈ M)).sep (fun A ↦ ∃ z ∈ I, ∀ p, p ∈ A ↔
      p ∈ R ∧ ∃ s ∈ S, p = _root_.ZFSet.pair z s)
    have hFM : F ∈ M := relFiberFamily_mem hM hIM hSM hRM
    have hfibF : ∀ z ∈ I, R.sep (fun p ↦ ∃ s ∈ S, p = _root_.ZFSet.pair z s) ∈ F := fun z hz ↦ by
      have hzM := htr.mem_of_mem hIM hz
      have hfibM : R.sep (fun p ↦ ∃ s ∈ S, p = _root_.ZFSet.pair z s) ∈ M :=
        (IsClassDefinable.congr (fun xs ↦ by
            simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
            exact ⟨fun ⟨s, hs, hp⟩ ↦ ⟨⟨s, htr.mem_of_mem hSM hs⟩, hs, hp⟩,
              fun ⟨s, hs, hp⟩ ↦ ⟨s.1, hs, hp⟩⟩)
          (isClassDefinable_ex_mem hSM
            (((isClassDefinable_isPair htr).fix ⟨z, hzM⟩).relabel ![0, 1]))).sep_mem
          htr hM.satisfiesComprehension hRM
      exact _root_.ZFSet.mem_sep.mpr
        ⟨_root_.ZFSet.mem_sep.mpr ⟨_root_.ZFSet.mem_powerset.mpr _root_.ZFSet.sep_subset, hfibM⟩,
          z, hz, fun _ ↦ _root_.ZFSet.mem_sep⟩
    have h0F : (∅ : _root_.ZFSet.{u}) ∉ F := fun hemp ↦ by
      obtain ⟨_, z, hz, hEq⟩ := _root_.ZFSet.mem_sep.mp hemp
      obtain ⟨s, hs, hzs⟩ := htot z hz
      exact _root_.ZFSet.notMem_empty _ ((hEq (_root_.ZFSet.pair z s)).mpr ⟨hzs, s, hs, rfl⟩)
    obtain ⟨c, hcM, hcF, hcMem⟩ := hAC F hFM h0F
    let f := R.sep (fun q ↦ ∃ A ∈ F, _root_.ZFSet.pair A q ∈ c)
    have hfM : f ∈ M := (IsClassDefinable.congr
      (fun _ ↦ ⟨fun ⟨A, hA, hp⟩ ↦ ⟨⟨A, htr.mem_of_mem hFM hA⟩, hA, hp⟩,
        fun ⟨A, hA, hp⟩ ↦ ⟨A.1, hA, hp⟩⟩)
      (isClassDefinable_ex_mem hFM (isClassDefinable_pairMem_const htr ⟨c, hcM⟩ 0 1))).sep_mem
      htr hM.satisfiesComprehension hRM
    refine ⟨f, hfM, ⟨fun p hp ↦ hRsub (_root_.ZFSet.sep_subset hp), fun z hz ↦ ?_⟩,
      _root_.ZFSet.sep_subset⟩
    let Az := R.sep (fun p ↦ ∃ s ∈ S, p = _root_.ZFSet.pair z s)
    have hAzF : Az ∈ F := hfibF z hz
    obtain ⟨q₀, hAzq₀, hq₀_uniq⟩ := hcF.2 Az hAzF
    obtain ⟨hq₀R, s₀, _, rfl⟩ := _root_.ZFSet.mem_sep.mp (hcMem Az hAzF q₀ hAzq₀)
    refine ⟨s₀, _root_.ZFSet.mem_sep.mpr ⟨hq₀R, Az, hAzF, hAzq₀⟩, fun s₁ hs₁ ↦ ?_⟩
    obtain ⟨_, A₁, hA₁F, hA₁q₁⟩ := _root_.ZFSet.mem_sep.mp hs₁
    obtain ⟨_, z₁, _, hEq₁⟩ := _root_.ZFSet.mem_sep.mp hA₁F
    obtain ⟨_, _, _, hpEq⟩ := (hEq₁ (_root_.ZFSet.pair z s₁)).mp (hcMem A₁ hA₁F _ hA₁q₁)
    obtain ⟨rfl, _⟩ := _root_.ZFSet.pair_injective hpEq
    have hA₁Eq : A₁ = Az := by ext p; rw [hEq₁ p, _root_.ZFSet.mem_sep]
    subst hA₁Eq
    exact (_root_.ZFSet.pair_injective (hq₀_uniq (_root_.ZFSet.pair z s₁) hA₁q₁)).2
  · let U := _root_.ZFSet.sUnion x
    have hUM : U ∈ M := hrud.sUnion_mem hxM
    let R := (x.prod U).sep (fun p ↦ ∃ a ∈ x, ∃ y ∈ a, p = _root_.ZFSet.pair a y)
    have hRM : R ∈ M := (IsClassDefinable.congr (fun _ ↦
      ⟨fun ⟨a, ha, y, hya, hp⟩ ↦ let haM := htr.mem_of_mem hxM ha
        ⟨⟨a, haM⟩, ha, ⟨y, htr.mem_of_mem haM hya⟩, hya, hp⟩,
       fun ⟨a, ha, y, hya, hp⟩ ↦ ⟨a.1, ha, y.1, hya, hp⟩⟩) <|
      isClassDefinable_ex_mem hxM (IsClassDefinable.ex
        ((IsClassDefinable.of_mem 0 1).and
          ((isClassDefinable_isPair htr).relabel ![1, 0, 2])))).sep_mem htr
      hM.satisfiesComprehension (hrud.prod_mem hxM hUM)
    have htot : ∀ a ∈ x, ∃ y ∈ U, _root_.ZFSet.pair a y ∈ R := fun a ha ↦ by
      obtain ⟨y, hya⟩ := exists_mem_of_ne_empty (fun h ↦ h0 (h ▸ ha))
      have hyU := _root_.ZFSet.mem_sUnion.mpr ⟨a, ha, hya⟩
      exact ⟨y, hyU,
        _root_.ZFSet.mem_sep.mpr ⟨_root_.ZFSet.pair_mem_prod.mpr ⟨ha, hyU⟩, a, ha, y, hya, rfl⟩⟩
    obtain ⟨f, hfM, hfF, hfR⟩ := hrel x hxM U hUM R hRM _root_.ZFSet.sep_subset htot
    refine ⟨f, hfM, hfF, fun a _ y hpay ↦ ?_⟩
    obtain ⟨_, _, _, _, hy'a', hpEq⟩ := _root_.ZFSet.mem_sep.mp (hfR hpay)
    obtain ⟨rfl, rfl⟩ := _root_.ZFSet.pair_injective hpEq
    exact hy'a'

/-- **Infinite Powerset Choice Equivalence for $\mathrm{AC}$** (da Silva 2020): over any transitive
$\mathrm{ZF}$-model class `M`, `M.SatisfiesChoice` holds if and only if every `M`-infinite set `X`
admits a choice function `c ∈ M` on `(X.powerset.sep (· ∈ M)) \ {∅}` into `X`. -/
theorem IsZFModel.satisfiesChoice_iff_forall_infinite_powerset_choice (hM : M.IsZFModel) :
    M.SatisfiesChoice ↔
      ∀ X, IsInfiniteIn M X →
        ∃ c ∈ M, _root_.ZFSet.IsFunc ((X.powerset.sep (· ∈ M)) \ {∅}) X c ∧
          ∀ Y ∈ (X.powerset.sep (· ∈ M)) \ {∅}, ∀ x, _root_.ZFSet.pair Y x ∈ c → x ∈ Y := by
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  refine ⟨fun hAC X hX ↦ ?_, fun hInf z hzM h0 ↦ ?_⟩
  · let P := (X.powerset.sep (· ∈ M)) \ {∅}
    have hPM : P ∈ M :=
      hrud.sdiff_mem (IsZFModel.powerset_sep_mem hM (isInfiniteIn_iff.mp hX).1)
        (IsZFModel.singleton_mem hM hrud.empty_mem)
    obtain ⟨c, hcM, hcF, hcMem⟩ := hAC P hPM fun h ↦
      (_root_.ZFSet.mem_sdiff.mp h).2 (_root_.ZFSet.mem_singleton.mpr rfl)
    refine ⟨c, hcM, ⟨fun p hp ↦ ?_, hcF.2⟩, hcMem⟩
    obtain ⟨Y, hYP, x, hxU, rfl⟩ := _root_.ZFSet.mem_prod.mp (hcF.1 hp)
    obtain ⟨Z, hZP, hxZ⟩ := _root_.ZFSet.mem_sUnion.mp hxU
    exact _root_.ZFSet.pair_mem_prod.mpr ⟨hYP, _root_.ZFSet.mem_powerset.mp
      (_root_.ZFSet.mem_sep.mp (_root_.ZFSet.mem_sdiff.mp hZP).1).1 hxZ⟩
  · let U := _root_.ZFSet.sUnion z
    have hUM : U ∈ M := hrud.sUnion_mem hzM
    obtain ⟨X, hXInf, hDom⟩ := IsZFModel.exists_isInfiniteIn_domIn hM hUM
    obtain ⟨_, hXM, f, hfM, hfInj⟩ := domIn_iff.mp hDom
    let P := (X.powerset.sep (· ∈ M)) \ {∅}
    have hPM : P ∈ M :=
      hrud.sdiff_mem (IsZFModel.powerset_sep_mem hM hXM) (IsZFModel.singleton_mem hM hrud.empty_mem)
    obtain ⟨c, hcM, hcF, hcMem⟩ := hInf X hXInf
    have himgP : ∀ a ∈ z, X.sep (fun b ↦ ∃ u ∈ a, _root_.ZFSet.pair u b ∈ f) ∈ P := fun a ha ↦ by
      have haM := htr.mem_of_mem hzM ha
      have himgM : X.sep (fun b ↦ ∃ u ∈ a, _root_.ZFSet.pair u b ∈ f) ∈ M :=
        (IsClassDefinable.congr (fun xs ↦ by
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            exact ⟨fun ⟨u, hu, hp⟩ ↦ ⟨⟨u, htr.mem_of_mem haM hu⟩, hu, hp⟩,
              fun ⟨u, hu, hp⟩ ↦ ⟨u.1, hu, hp⟩⟩)
          (isClassDefinable_ex_mem haM (isClassDefinable_pairMem_const htr ⟨f, hfM⟩ 0 1))).sep_mem
          htr hM.satisfiesComprehension hXM
      obtain ⟨u₀, hu₀a⟩ := exists_mem_of_ne_empty (fun h ↦ h0 (h ▸ ha))
      obtain ⟨b₀, hu₀b₀, _⟩ := hfInj.1.2 u₀ (_root_.ZFSet.mem_sUnion.mpr ⟨a, ha, hu₀a⟩)
      refine _root_.ZFSet.mem_sdiff.mpr ⟨_root_.ZFSet.mem_sep.mpr
        ⟨_root_.ZFSet.mem_powerset.mpr _root_.ZFSet.sep_subset, himgM⟩,
        _root_.ZFSet.mem_singleton.not.mpr fun hemp ↦ ?_⟩
      have hb₀ : b₀ ∈ X.sep (fun b ↦ ∃ u ∈ a, _root_.ZFSet.pair u b ∈ f) := _root_.ZFSet.mem_sep.mpr
        ⟨(_root_.ZFSet.pair_mem_prod.mp (hfInj.1.1 hu₀b₀)).2, u₀, hu₀a, hu₀b₀⟩
      rw [hemp] at hb₀; exact _root_.ZFSet.notMem_empty b₀ hb₀
    let g := (z.prod U).sep (fun p ↦ ∃ a ∈ z, ∃ y ∈ a, ∃ Y ∈ P, ∃ b ∈ X,
      p = _root_.ZFSet.pair a y ∧ (∀ w, w ∈ Y ↔ w ∈ X ∧ ∃ u ∈ a, _root_.ZFSet.pair u w ∈ f) ∧
        _root_.ZFSet.pair Y b ∈ c ∧ _root_.ZFSet.pair y b ∈ f)
    have hgM : g ∈ M := (IsClassDefinable.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      refine ⟨fun ⟨a, ha, y, hya, Y, hYP, b, hbX, hp, hYEq, hYb, hyb⟩ ↦ ?_,
        fun ⟨a, ha, y, hya, Y, hYP, b, hbX, hp, hYEq, hYb, hyb⟩ ↦ ?_⟩
      · have haM := htr.mem_of_mem hzM ha
        refine ⟨⟨a, haM⟩, ha, ⟨y, htr.mem_of_mem haM hya⟩, hya, ⟨Y, htr.mem_of_mem hPM hYP⟩, hYP,
          ⟨b, htr.mem_of_mem hXM hbX⟩, hbX, hp, fun w ↦ ?_, hYb, hyb⟩
        rw [hYEq w.1]
        exact and_congr_right fun _ ↦ ⟨fun ⟨u, hua, huw⟩ ↦ ⟨⟨u, htr.mem_of_mem haM hua⟩, hua, huw⟩,
          fun ⟨u, hua, huw⟩ ↦ ⟨u.1, hua, huw⟩⟩
      · refine ⟨a.1, ha, y.1, hya, Y.1, hYP, b.1, hbX, hp, fun w ↦ ?_, hYb, hyb⟩
        exact ⟨fun hwY ↦ let ⟨hwX, u, hua, huw⟩ := (hYEq ⟨w, htr.mem_of_mem Y.2 hwY⟩).mp hwY
          ⟨hwX, u.1, hua, huw⟩, fun ⟨hwX, u, hua, huw⟩ ↦
          (hYEq ⟨w, htr.mem_of_mem hXM hwX⟩).mpr
            ⟨hwX, ⟨u, htr.mem_of_mem a.2 hua⟩, hua, huw⟩⟩) <|
      isClassDefinable_ex_mem hzM <| IsClassDefinable.ex <| (IsClassDefinable.of_mem 0 1).and <|
        isClassDefinable_ex_mem hPM <| isClassDefinable_ex_mem hXM <|
          ((isClassDefinable_isPair htr).relabel ![3, 2, 4]).and <|
          (IsClassDefinable.all ((IsClassDefinable.of_mem 0 2).iff
            ((IsClassDefinable.of_mem_const 0 ⟨X, hXM⟩).and
              (IsClassDefinable.ex ((IsClassDefinable.of_mem 0 5).and
                (isClassDefinable_pairMem_const htr ⟨f, hfM⟩ 0 1)))))).and <|
          (isClassDefinable_pairMem_const htr ⟨c, hcM⟩ 1 0).and
            (isClassDefinable_pairMem_const htr ⟨f, hfM⟩ 2 0)).sep_mem htr
      hM.satisfiesComprehension (hrud.prod_mem hzM hUM)
    refine ⟨g, hgM, ⟨_root_.ZFSet.sep_subset, fun a ha ↦ ?_⟩, fun a _ y hpay ↦ ?_⟩
    · let Ya := X.sep (fun b ↦ ∃ u ∈ a, _root_.ZFSet.pair u b ∈ f)
      have hYaP : Ya ∈ P := himgP a ha
      obtain ⟨b₀, hYab₀, hb₀_uniq⟩ := hcF.2 Ya hYaP
      obtain ⟨hb₀X, y₀, hy₀a, hy₀b₀⟩ := _root_.ZFSet.mem_sep.mp (hcMem Ya hYaP b₀ hYab₀)
      have hy₀U := _root_.ZFSet.mem_sUnion.mpr ⟨a, ha, hy₀a⟩
      refine ⟨y₀, _root_.ZFSet.mem_sep.mpr ⟨_root_.ZFSet.pair_mem_prod.mpr ⟨ha, hy₀U⟩, a, ha, y₀,
        hy₀a, Ya, hYaP, b₀, hb₀X, rfl, fun _ ↦ _root_.ZFSet.mem_sep, hYab₀, hy₀b₀⟩,
        fun y₁ hy₁ ↦ ?_⟩
      obtain ⟨_, _, _, y₁', hy₁'a, Y₁, _, b₁, _, hpEq, hY₁Eq, hY₁b₁, hy₁'b₁⟩ :=
        _root_.ZFSet.mem_sep.mp hy₁
      obtain ⟨rfl, hyEq⟩ := _root_.ZFSet.pair_injective hpEq
      subst hyEq
      have hY₁Ya : Y₁ = Ya := by ext w; rw [hY₁Eq w, _root_.ZFSet.mem_sep]
      subst hY₁Ya
      have hbEq : b₁ = b₀ := hb₀_uniq b₁ hY₁b₁
      rw [hbEq] at hy₁'b₁
      exact hfInj.2 y₁ (_root_.ZFSet.mem_sUnion.mpr ⟨a, ha, hy₁'a⟩) y₀ hy₀U b₀ hy₁'b₁ hy₀b₀
    · obtain ⟨_, _, _, _, hy'a', _, _, _, _, hpEq, _⟩ := _root_.ZFSet.mem_sep.mp hpay
      obtain ⟨rfl, rfl⟩ := _root_.ZFSet.pair_injective hpEq; exact hy'a'

/-- Over any transitive $\mathrm{ZF}$-model class `M`, `PaperLib.ZFClass.SatisfiesCountableChoice M`
is equivalent to the existence of choice functions in `M` for all countably infinite families in
`M` without `∅`. -/
theorem IsZFModel.satisfiesCountableChoice_iff_countablyInfinite (hM : M.IsZFModel) :
    SatisfiesCountableChoice M ↔
      ∀ x, IsCountablyInfiniteIn M x → (∅ : _root_.ZFSet.{u}) ∉ x →
        ∃ c ∈ M, _root_.ZFSet.IsFunc x (_root_.ZFSet.sUnion x) c ∧
          ∀ a ∈ x, ∀ y, _root_.ZFSet.pair a y ∈ c → y ∈ a :=
  ⟨fun h x hx h0 ↦ h x (isCountablyInfiniteIn_iff.mp hx).1
    (IsZFModel.isCountableIn_of_isCountablyInfiniteIn hM hx) h0,
    fun h x _ hxCnt h0 ↦
      (IsZFModel.isCountableIn_iff_isFiniteIn_or_isCountablyInfiniteIn hM).mp hxCnt |>.elim
        (fun hxFin ↦ IsZFModel.exists_choice_of_isFiniteIn hM hxFin h0)
        (fun hxInf ↦ h x hxInf h0)⟩

/-- **$\omega$-Sequence Characterization of $\mathrm{AC}_\omega$** (Howard & Rubin 1998, Form 8):
over any transitive $\mathrm{ZF}$-model class `M`, `PaperLib.ZFClass.SatisfiesCountableChoice M`
holds if and only if every function `X : ω → U` in `M` with nonempty values admits a selector
`g : ω → ⋃ U` in `M`. -/
theorem IsZFModel.satisfiesCountableChoice_iff_omegaSeq (hM : M.IsZFModel) :
    SatisfiesCountableChoice M ↔
      ∀ U ∈ M, ∀ X ∈ M, _root_.ZFSet.IsFunc (Ordinal.omega0 : Ordinal.{u}).toZFSet U X →
        (∀ n : ℕ, ∀ y, _root_.ZFSet.pair (n : Ordinal.{u}).toZFSet y ∈ X → y ≠ ∅) →
        ∃ g ∈ M, _root_.ZFSet.IsFunc (Ordinal.omega0 : Ordinal.{u}).toZFSet
            (_root_.ZFSet.sUnion U) g ∧
          ∀ n : ℕ, ∀ y z, _root_.ZFSet.pair (n : Ordinal.{u}).toZFSet y ∈ X →
            _root_.ZFSet.pair (n : Ordinal.{u}).toZFSet z ∈ g → z ∈ y := by
  classical
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  let ωSet := (Ordinal.omega0 : Ordinal.{u}).toZFSet
  have hωM : ωSet ∈ M := IsZFModel.toZFSet_omega0_mem hM
  refine ⟨fun hCC U hUM X hXM hXF hne ↦ ?_, fun hseq ↦ ?_⟩
  · let R := U.sep (fun y ↦ ∃ u ∈ ωSet, _root_.ZFSet.pair u y ∈ X)
    have hRM : R ∈ M := (IsClassDefinable.congr
      (fun _ ↦ ⟨fun ⟨u, hu, hp⟩ ↦ ⟨⟨u, htr.mem_of_mem hωM hu⟩, hu, hp⟩,
        fun ⟨u, hu, hp⟩ ↦ ⟨u.1, hu, hp⟩⟩)
      (isClassDefinable_ex_mem hωM (isClassDefinable_pairMem_const htr ⟨X, hXM⟩ 0 1))).sep_mem
      htr hM.satisfiesComprehension hUM
    have h0R : (∅ : _root_.ZFSet.{u}) ∉ R := fun hemp ↦ by
      obtain ⟨_, u, hu, hp⟩ := _root_.ZFSet.mem_sep.mp hemp
      obtain ⟨n, rfl⟩ := exists_nat_of_mem_omega0 hu
      exact hne n ∅ hp rfl
    let ell := (R.prod ωSet).sep (fun p ↦ ∃ y ∈ R, ∃ u ∈ ωSet,
      p = _root_.ZFSet.pair y u ∧ _root_.ZFSet.pair u y ∈ X ∧
        ∀ v ∈ u, _root_.ZFSet.pair v y ∉ X)
    have hellM : ell ∈ M := (IsClassDefinable.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact ⟨fun ⟨y, hy, u, hu, hp, hux, hmin⟩ ↦
        ⟨⟨y, htr.mem_of_mem hRM hy⟩, hy, ⟨u, htr.mem_of_mem hωM hu⟩, hu, hp, hux,
          fun v hv ↦ hmin v.1 hv⟩,
        fun ⟨y, hy, u, hu, hp, hux, hmin⟩ ↦
          ⟨y.1, hy, u.1, hu, hp, hux, fun v hv ↦ hmin ⟨v, htr.mem_of_mem u.2 hv⟩ hv⟩⟩) <|
      isClassDefinable_ex_mem hRM <| isClassDefinable_ex_mem hωM <|
        ((isClassDefinable_isPair htr).relabel ![1, 0, 2]).and <|
          (isClassDefinable_pairMem_const htr ⟨X, hXM⟩ 0 1).and <|
            IsClassDefinable.all ((IsClassDefinable.of_mem 0 1).imp
              ((isClassDefinable_pairMem_const htr ⟨X, hXM⟩ 0 2).not))).sep_mem htr
      hM.satisfiesComprehension (hrud.prod_mem hRM hωM)
    have hellInj : _root_.ZFSet.IsZFInjection R ωSet ell := by
      refine ⟨⟨_root_.ZFSet.sep_subset, fun y hy ↦ ?_⟩, fun y₁ _ y₂ _ u h1 h2 ↦ ?_⟩
      · obtain ⟨_, u₀, hu₀, hp₀⟩ := _root_.ZFSet.mem_sep.mp hy
        obtain ⟨n₀, rfl⟩ := exists_nat_of_mem_omega0 hu₀
        have hex : ∃ n : ℕ, _root_.ZFSet.pair (n : Ordinal.{u}).toZFSet y ∈ X := ⟨n₀, hp₀⟩
        let m := Nat.find hex
        refine ⟨(m : Ordinal.{u}).toZFSet, _root_.ZFSet.mem_sep.mpr
          ⟨_root_.ZFSet.pair_mem_prod.mpr ⟨hy, natToZF_mem_omega0 m⟩, y, hy, _,
            natToZF_mem_omega0 m, rfl, Nat.find_spec hex, fun v hv ↦ ?_⟩, fun u' hu' ↦ ?_⟩
        · obtain ⟨k, rfl⟩ := exists_nat_of_mem_omega0
            ((_root_.ZFSet.isOrdinal_toZFSet Ordinal.omega0).isTransitive.mem_trans hv
              (natToZF_mem_omega0 m))
          exact Nat.find_min hex (Nat.cast_lt.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp hv))
        · obtain ⟨_, y', _, u'', hu'', hpEq, hu''X, hmin'⟩ := _root_.ZFSet.mem_sep.mp hu'
          obtain ⟨hyEq, rfl⟩ := _root_.ZFSet.pair_injective hpEq
          subst hyEq
          obtain ⟨k, rfl⟩ := exists_nat_of_mem_omega0 hu''
          rcases lt_trichotomy k m with hlt | rfl | hgt
          · exact (Nat.find_min hex hlt hu''X).elim
          · rfl
          · exact (hmin' _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr hgt))
              (Nat.find_spec hex)).elim
      · obtain ⟨_, _, _, _, _, hp1, hX1, _⟩ := _root_.ZFSet.mem_sep.mp h1
        obtain ⟨_, _, _, _, _, hp2, hX2, _⟩ := _root_.ZFSet.mem_sep.mp h2
        obtain ⟨rfl, rfl⟩ := _root_.ZFSet.pair_injective hp1
        obtain ⟨rfl, rfl⟩ := _root_.ZFSet.pair_injective hp2
        exact (hXF.2 _ (_root_.ZFSet.pair_mem_prod.mp (hXF.1 hX1)).1).unique hX1 hX2
    obtain ⟨c, hcM, hcF, hcMem⟩ :=
      hCC R hRM (isCountableIn_iff.mpr (domIn_iff.mpr ⟨hRM, hωM, ell, hellM, hellInj⟩)) h0R
    have hXR : _root_.ZFSet.IsFunc ωSet R X :=
      ⟨fun p hp ↦ let ⟨u, hu, y, hy, hpEq⟩ := _root_.ZFSet.mem_prod.mp (hXF.1 hp)
        hpEq ▸ _root_.ZFSet.pair_mem_prod.mpr ⟨hu, _root_.ZFSet.mem_sep.mpr ⟨hy, u, hu, hpEq ▸ hp⟩⟩,
        hXF.2⟩
    have hcU : _root_.ZFSet.IsFunc R (_root_.ZFSet.sUnion U) c :=
      ⟨fun p hp ↦ let ⟨y, hy, z, hz, hpEq⟩ := _root_.ZFSet.mem_prod.mp (hcF.1 hp)
        let ⟨w, hwR, hzw⟩ := _root_.ZFSet.mem_sUnion.mp hz
        hpEq ▸ _root_.ZFSet.pair_mem_prod.mpr
          ⟨hy, _root_.ZFSet.mem_sUnion.mpr ⟨w, (_root_.ZFSet.mem_sep.mp hwR).1, hzw⟩⟩, hcF.2⟩
    refine ⟨_root_.ZFSet.zfComp ωSet (_root_.ZFSet.sUnion U) X c,
      PaperLib.ZFSet.zfComp_mem_of_isZFModel hM hωM (hrud.sUnion_mem hUM) hXM hcM,
      zfComp_isFunc hXR hcU, fun n y z hny hnz ↦ ?_⟩
    obtain ⟨_, _, y', _, hpEq, h1, h2⟩ := _root_.ZFSet.mem_sep.mp hnz
    obtain ⟨rfl, rfl⟩ := _root_.ZFSet.pair_injective hpEq
    have hyEq : y' = y := (hXF.2 _ (natToZF_mem_omega0 n)).unique h1 hny
    rw [hyEq] at h2
    exact hcMem y (_root_.ZFSet.mem_sep.mpr ⟨(_root_.ZFSet.pair_mem_prod.mp (hXF.1 hny)).2,
      _, natToZF_mem_omega0 n, hny⟩) z h2
  · rw [IsZFModel.satisfiesCountableChoice_iff_countablyInfinite hM]
    intro x hx h0
    obtain ⟨hxM, X, hXM, hXBij⟩ := isCountablyInfiniteIn_iff.mp hx
    obtain ⟨g, hgM, hgF, hgMem⟩ := hseq x hxM X hXM hXBij.1 fun _ y hny hemp ↦
      h0 (hemp ▸ (_root_.ZFSet.pair_mem_prod.mp (hXBij.1.1 hny)).2)
    have hinvM := PaperLib.ZFSet.zfInv_mem_of_isZFModel hM hωM hxM hXM
    refine ⟨_root_.ZFSet.zfComp x (_root_.ZFSet.sUnion x) (_root_.ZFSet.zfInv x ωSet X) g,
      PaperLib.ZFSet.zfComp_mem_of_isZFModel hM hxM (hrud.sUnion_mem hxM) hinvM hgM,
      zfComp_isFunc (_root_.ZFSet.zfInv_isZFBijection hXBij).1 hgF, fun a _ z haz ↦ ?_⟩
    obtain ⟨_, _, u, _, hpEq, h1, h2⟩ := _root_.ZFSet.mem_sep.mp haz
    obtain ⟨rfl, rfl⟩ := _root_.ZFSet.pair_injective hpEq
    obtain ⟨_, _, _, hpInv, huX⟩ := _root_.ZFSet.mem_sep.mp h1
    obtain ⟨rfl, rfl⟩ := _root_.ZFSet.pair_injective hpInv
    obtain ⟨n, rfl⟩ := exists_nat_of_mem_omega0 (_root_.ZFSet.pair_mem_prod.mp (hXBij.1.1 huX)).1
    exact hgMem n a z huX h2

end Equivalences

/-! ### 2. The Implication Hierarchy $\mathrm{AC} \Rightarrow \mathrm{DC} \Rightarrow
\mathrm{AC}_\omega$ -/

section ImplicationHierarchy

variable {M : ZFClass.{u}}

private def IsOrbitApprox (X x₀ s u g : _root_.ZFSet.{u}) : Prop :=
  _root_.ZFSet.IsFunc (insert u u) X g ∧ _root_.ZFSet.pair ∅ x₀ ∈ g ∧
    ∀ k ∈ u, ∀ a b,
      _root_.ZFSet.pair k a ∈ g → _root_.ZFSet.pair (insert k k) b ∈ g → _root_.ZFSet.pair a b ∈ s

private lemma exists_orbitApprox_mem (hM : M.IsZFModel) {X x₀ s : _root_.ZFSet.{u}}
    (hx₀X : x₀ ∈ X) (hx₀M : x₀ ∈ M) (hXM : X ∈ M) (hs : _root_.ZFSet.IsFunc X X s) :
    ∀ n : ℕ, ∃ g ∈ ((Ordinal.omega0 : Ordinal.{u}).toZFSet.prod X).powerset.sep (· ∈ M),
      IsOrbitApprox X x₀ s (n : Ordinal.{u}).toZFSet g
  | 0 => by
    let g₀ : _root_.ZFSet.{u} := {_root_.ZFSet.pair ∅ x₀}
    have hg₀M : g₀ ∈ M :=
      IsZFModel.singleton_mem hM (IsZFModel.pair_mem hM hM.isRudimentaryClosed.empty_mem hx₀M)
    have h0Eq : ((0 : ℕ) : Ordinal.{u}).toZFSet = ∅ := by simp
    refine ⟨g₀, _root_.ZFSet.mem_sep.mpr ⟨_root_.ZFSet.mem_powerset.mpr fun p hp ↦ ?_, hg₀M⟩, ?_⟩
    · rw [_root_.ZFSet.mem_singleton.mp hp]
      exact _root_.ZFSet.pair_mem_prod.mpr ⟨h0Eq ▸ natToZF_mem_omega0 0, hx₀X⟩
    · rw [h0Eq]
      have hF0 : _root_.ZFSet.IsFunc ∅ X ∅ :=
        ⟨_root_.ZFSet.empty_subset _, fun _ h ↦ (_root_.ZFSet.notMem_empty _ h).elim⟩
      have hins : insert (_root_.ZFSet.pair ∅ x₀) ∅ = g₀ := by ext z; simp [g₀]
      exact ⟨hins ▸ isFunc_insert_ord hx₀X hF0, _root_.ZFSet.mem_singleton.mpr rfl,
        fun _ hk ↦ (_root_.ZFSet.notMem_empty _ hk).elim⟩
  | n + 1 => by
    obtain ⟨g, hgP, hgF, hg0, hgStep⟩ := exists_orbitApprox_mem hM hx₀X hx₀M hXM hs n
    let N := (n : Ordinal.{u}).toZFSet
    let N1 := ((n + 1 : ℕ) : Ordinal.{u}).toZFSet
    have hN1 : N1 = insert N N := natToZF_succ n
    obtain ⟨aₙ, hNaₙ, _⟩ := hgF.2 N (_root_.ZFSet.mem_insert _ _)
    obtain ⟨bₙ, haₙbₙ, _⟩ := hs.2 aₙ (_root_.ZFSet.pair_mem_prod.mp (hgF.1 hNaₙ)).2
    have hbₙX := (_root_.ZFSet.pair_mem_prod.mp (hs.1 haₙbₙ)).2
    let g' := insert (_root_.ZFSet.pair N1 bₙ) g
    have hg'M : g' ∈ M := IsZFModel.insert_mem hM
      (IsZFModel.pair_mem hM (IsZFModel.natToZFSet_mem hM (n + 1))
        (hM.isTransitiveClass.mem_of_mem hXM hbₙX))
      (_root_.ZFSet.mem_sep.mp hgP).2
    have hgF' : _root_.ZFSet.IsFunc N1 X g := by rw [hN1]; exact hgF
    refine ⟨g', _root_.ZFSet.mem_sep.mpr ⟨_root_.ZFSet.mem_powerset.mpr fun p hp ↦ ?_, hg'M⟩,
      isFunc_insert_ord hbₙX hgF', _root_.ZFSet.mem_insert_of_mem _ hg0,
      fun k hk a b hka hkb ↦ ?_⟩
    · rcases _root_.ZFSet.mem_insert_iff.mp hp with rfl | hpg
      · exact _root_.ZFSet.pair_mem_prod.mpr ⟨natToZF_mem_omega0 (n + 1), hbₙX⟩
      · exact _root_.ZFSet.mem_powerset.mp (_root_.ZFSet.mem_sep.mp hgP).1 hpg
    · have hkN1 : k ∈ N1 := hk
      have hka_g : _root_.ZFSet.pair k a ∈ g :=
        (_root_.ZFSet.mem_insert_iff.mp hka).resolve_left fun hpeq ↦
          _root_.ZFSet.mem_irrefl N1 ((_root_.ZFSet.pair_injective hpeq).1 ▸ hkN1)
      rw [hN1] at hkN1
      rcases _root_.ZFSet.mem_insert_iff.mp hkN1 with rfl | hkN
      · have haEq : a = aₙ := (hgF.2 N (_root_.ZFSet.mem_insert _ _)).unique hka_g hNaₙ
        subst haEq
        rcases _root_.ZFSet.mem_insert_iff.mp hkb with hpeq | hpg
        · exact (_root_.ZFSet.pair_injective hpeq).2 ▸ haₙbₙ
        · have hmem : insert N N ∈ N1 := (_root_.ZFSet.pair_mem_prod.mp (hgF'.1 hpg)).1
          rw [← hN1] at hmem; exact (_root_.ZFSet.mem_irrefl N1 hmem).elim
      · rcases _root_.ZFSet.mem_insert_iff.mp hkb with hpeq | hkb_g
        · exfalso
          obtain ⟨m, rfl⟩ := exists_nat_of_mem_omega0
            ((_root_.ZFSet.isOrdinal_toZFSet Ordinal.omega0).isTransitive.mem_trans hkN
              (natToZF_mem_omega0 n))
          have hlt : m < n := Nat.cast_lt.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp hkN)
          have hp1 := (_root_.ZFSet.pair_injective hpeq).1
          rw [← natToZF_succ m] at hp1
          have : m + 1 = n + 1 := natToZF_inj hp1
          omega
        · exact hgStep k hkN a b hka_g hkb_g

private lemma orbitApprox_unique {X x₀ s : _root_.ZFSet.{u}} (hs : _root_.ZFSet.IsFunc X X s) :
    ∀ {k n₁ n₂ : ℕ} {g₁ g₂ a₁ a₂ : _root_.ZFSet.{u}},
      k ≤ n₁ → k ≤ n₂ →
      IsOrbitApprox X x₀ s (n₁ : Ordinal.{u}).toZFSet g₁ →
      IsOrbitApprox X x₀ s (n₂ : Ordinal.{u}).toZFSet g₂ →
      _root_.ZFSet.pair (k : Ordinal.{u}).toZFSet a₁ ∈ g₁ →
      _root_.ZFSet.pair (k : Ordinal.{u}).toZFSet a₂ ∈ g₂ → a₁ = a₂
  | 0, _, _, g₁, g₂, a₁, a₂, _, _, hg₁, hg₂, hp₁, hp₂ => by
    have h0 : ((0 : ℕ) : Ordinal.{u}).toZFSet = ∅ := by simp
    rw [h0] at hp₁ hp₂
    exact
      ((hg₁.1.2 ∅ (_root_.ZFSet.pair_mem_prod.mp (hg₁.1.1 hg₁.2.1)).1).unique hp₁ hg₁.2.1).trans
        ((hg₂.1.2 ∅ (_root_.ZFSet.pair_mem_prod.mp (hg₂.1.1 hg₂.2.1)).1).unique
          hp₂ hg₂.2.1).symm
  | k + 1, n₁, n₂, g₁, g₂, a₁, a₂, hk₁, hk₂, hg₁, hg₂, hp₁, hp₂ => by
    let K := (k : Ordinal.{u}).toZFSet
    have hkN₁ : K ∈ (n₁ : Ordinal.{u}).toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr (Nat.lt_of_succ_le hk₁))
    have hkN₂ : K ∈ (n₂ : Ordinal.{u}).toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr (Nat.lt_of_succ_le hk₂))
    obtain ⟨b₁, hkb₁, _⟩ := hg₁.1.2 K (_root_.ZFSet.mem_insert_of_mem _ hkN₁)
    obtain ⟨b₂, hkb₂, _⟩ := hg₂.1.2 K (_root_.ZFSet.mem_insert_of_mem _ hkN₂)
    have hbEq : b₁ = b₂ := orbitApprox_unique hs (Nat.le_of_succ_le hk₁) (Nat.le_of_succ_le hk₂)
      hg₁ hg₂ hkb₁ hkb₂
    subst hbEq
    rw [natToZF_succ k] at hp₁ hp₂
    exact (hs.2 b₁ (_root_.ZFSet.pair_mem_prod.mp (hg₁.1.1 hkb₁)).2).unique
      (hg₁.2.2 K hkN₁ b₁ a₁ hkb₁ hp₁) (hg₂.2.2 K hkN₂ b₁ a₂ hkb₂ hp₂)

private lemma orbitGraph_mem (hM : M.IsZFModel) {X x₀ s P : _root_.ZFSet.{u}}
    (hXM : X ∈ M) (hx₀M : x₀ ∈ M) (hsM : s ∈ M) (hPM : P ∈ M) :
    ((Ordinal.omega0 : Ordinal.{u}).toZFSet.prod X).sep (fun p ↦
      ∃ u ∈ (Ordinal.omega0 : Ordinal.{u}).toZFSet, ∃ x ∈ X, ∃ g ∈ P,
        p = _root_.ZFSet.pair u x ∧ IsOrbitApprox X x₀ s u g ∧ _root_.ZFSet.pair u x ∈ g) ∈ M := by
  let htr := hM.isTransitiveClass
  let ωSet := (Ordinal.omega0 : Ordinal.{u}).toZFSet
  have hωM : ωSet ∈ M := IsZFModel.toZFSet_omega0_mem hM
  let p₀ := _root_.ZFSet.pair ∅ x₀
  have hp₀M : p₀ ∈ M := IsZFModel.pair_mem hM hM.isRudimentaryClosed.empty_mem hx₀M
  have hdefApprox : M.IsClassDefinable 2 (fun xs ↦ IsOrbitApprox X x₀ s (xs 0).1 (xs 1).1) :=
    IsClassDefinable.congr (fun xs ↦ by
      simp only [IsOrbitApprox, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      refine ⟨fun ⟨hgF, hg0, hgS⟩ ↦
        ⟨⟨⟨insert (xs 0).1 (xs 0).1, IsZFModel.insert_mem hM (xs 0).2 (xs 0).2⟩, rfl, hgF⟩, hg0,
          fun k a b k' hk hk' hka hkb ↦ hgS k.1 hk a.1 b.1 hka (hk' ▸ hkb)⟩,
        fun ⟨⟨_, hd, hgF⟩, hg0, hgS⟩ ↦ ⟨hd ▸ hgF, hg0, fun k hk a b hka hkb ↦ ?_⟩⟩
      have hkM := htr.mem_of_mem (xs 0).2 hk
      exact hgS ⟨k, hkM⟩ ⟨a, _root_.ZFSet.pair_right_mem htr (htr.mem_of_mem (xs 1).2 hka)⟩
        ⟨b, _root_.ZFSet.pair_right_mem htr (htr.mem_of_mem (xs 1).2 hkb)⟩
        ⟨insert k k, IsZFModel.insert_mem hM hkM hkM⟩ hk rfl hka hkb) <|
    (IsClassDefinable.ex (((isClassDefinable_isInsert htr).relabel ![1, 1, 0]).and
      ((((isClassDefinable_isFunc htr).relabel ![1, 0, 2]).fix ⟨X, hXM⟩).relabel ![0, 2]))).and
      ((((IsClassDefinable.of_mem 0 1).fix ⟨p₀, hp₀M⟩).relabel ![1]).and
        (IsClassDefinable.all (IsClassDefinable.all (IsClassDefinable.all (IsClassDefinable.all
          ((IsClassDefinable.of_mem 3 4).imp
            (((isClassDefinable_isInsert htr).relabel ![3, 3, 0]).imp
              (((isClassDefinable_pairMem htr).relabel ![3, 2, 5]).imp
                (((isClassDefinable_pairMem htr).relabel ![0, 1, 5]).imp
                  (isClassDefinable_pairMem_const htr ⟨s, hsM⟩ 2 1))))))))))
  exact (IsClassDefinable.congr (fun _ ↦
    ⟨fun ⟨u, hu, x, hx, g, hg, hp, hap, hux⟩ ↦
      ⟨⟨u, htr.mem_of_mem hωM hu⟩, hu, ⟨x, htr.mem_of_mem hXM hx⟩, hx,
        ⟨g, htr.mem_of_mem hPM hg⟩, hg, hp, hap, hux⟩,
     fun ⟨u, hu, x, hx, g, hg, hp, hap, hux⟩ ↦ ⟨u.1, hu, x.1, hx, g.1, hg, hp, hap, hux⟩⟩) <|
    isClassDefinable_ex_mem hωM <| isClassDefinable_ex_mem hXM <| isClassDefinable_ex_mem hPM <|
      ((isClassDefinable_isPair htr).relabel ![2, 1, 3]).and <|
        (hdefApprox.relabel ![2, 0]).and
          ((isClassDefinable_pairMem htr).relabel ![2, 1, 0])).sep_mem htr
    hM.satisfiesComprehension (hM.isRudimentaryClosed.prod_mem hωM hXM)

/-- **$\mathrm{AC} \implies \mathrm{DC}$ in Transitive $\mathrm{ZF}$ Models**: every transitive
$\mathrm{ZF}$-model class satisfying `SatisfiesChoice` also satisfies
`SatisfiesDependentChoices`. -/
theorem IsZFModel.satisfiesDependentChoices_of_satisfiesChoice (hM : M.IsZFModel)
    (hAC : M.SatisfiesChoice) : M.SatisfiesDependentChoices := by
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  let ωSet := (Ordinal.omega0 : Ordinal.{u}).toZFSet
  intro X hXM hXne R hRM htot
  let R' := R ∩ (X.prod X)
  have hR'M : R' ∈ M := hrud.inter_mem hRM (hrud.prod_mem hXM hXM)
  obtain ⟨s, hsM, hsF, hsSub⟩ :=
    (IsZFModel.satisfiesChoice_iff_forall_rel_exists_func hM).mp hAC X hXM X hXM R' hR'M
      (fun _ hz ↦ (_root_.ZFSet.mem_inter.mp hz).2) fun x hx ↦
        let ⟨y, hy, hxy⟩ := htot x hx
        ⟨y, hy, _root_.ZFSet.mem_inter.mpr ⟨hxy, _root_.ZFSet.pair_mem_prod.mpr ⟨hx, hy⟩⟩⟩
  obtain ⟨x₀, hx₀X⟩ := exists_mem_of_ne_empty hXne
  have hx₀M : x₀ ∈ M := htr.mem_of_mem hXM hx₀X
  let P := (ωSet.prod X).powerset.sep (· ∈ M)
  have hPM : P ∈ M :=
    IsZFModel.powerset_sep_mem hM (hrud.prod_mem (IsZFModel.toZFSet_omega0_mem hM) hXM)
  let f := (ωSet.prod X).sep (fun p ↦
    ∃ u ∈ ωSet, ∃ x ∈ X, ∃ g ∈ P,
      p = _root_.ZFSet.pair u x ∧ IsOrbitApprox X x₀ s u g ∧ _root_.ZFSet.pair u x ∈ g)
  refine ⟨f, orbitGraph_mem hM hXM hx₀M hsM hPM, ⟨_root_.ZFSet.sep_subset, fun u hu ↦ ?_⟩,
    fun n x y hnx hny ↦ ?_⟩
  · obtain ⟨n, rfl⟩ := exists_nat_of_mem_omega0 hu
    obtain ⟨g, hgP, hgAp⟩ := exists_orbitApprox_mem hM hx₀X hx₀M hXM hsF n
    obtain ⟨x, hnx, _⟩ := hgAp.1.2 (n : Ordinal.{u}).toZFSet (_root_.ZFSet.mem_insert _ _)
    have hxX := (_root_.ZFSet.pair_mem_prod.mp (hgAp.1.1 hnx)).2
    refine ⟨x, _root_.ZFSet.mem_sep.mpr ⟨_root_.ZFSet.pair_mem_prod.mpr ⟨hu, hxX⟩,
      _, hu, x, hxX, g, hgP, rfl, hgAp, hnx⟩, fun x' hx' ↦ ?_⟩
    obtain ⟨_, _, _, _, _, g', _, hpEq, hg'Ap, hnx'⟩ := _root_.ZFSet.mem_sep.mp hx'
    obtain ⟨rfl, rfl⟩ := _root_.ZFSet.pair_injective hpEq
    exact orbitApprox_unique hsF le_rfl le_rfl hg'Ap hgAp hnx' hnx
  · obtain ⟨_, _, _, _, _, g₁, _, hp1, hg₁Ap, hnx₁⟩ := _root_.ZFSet.mem_sep.mp hnx
    obtain ⟨_, _, _, _, _, g₂, _, hp2, hg₂Ap, hny₂⟩ := _root_.ZFSet.mem_sep.mp hny
    obtain ⟨rfl, rfl⟩ := _root_.ZFSet.pair_injective hp1
    obtain ⟨rfl, rfl⟩ := _root_.ZFSet.pair_injective hp2
    obtain ⟨g, _, hgAp⟩ := exists_orbitApprox_mem hM hx₀X hx₀M hXM hsF (n + 1)
    let N := (n : Ordinal.{u}).toZFSet
    have hN_lt : N ∈ ((n + 1 : ℕ) : Ordinal.{u}).toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self n))
    obtain ⟨x', hnx'g, _⟩ := hgAp.1.2 N (_root_.ZFSet.mem_insert_of_mem _ hN_lt)
    obtain ⟨y', hny'g, _⟩ :=
      hgAp.1.2 ((n + 1 : ℕ) : Ordinal.{u}).toZFSet (_root_.ZFSet.mem_insert _ _)
    have hxEq : x = x' := orbitApprox_unique hsF le_rfl (Nat.le_succ n) hg₁Ap hgAp hnx₁ hnx'g
    have hyEq : y = y' := orbitApprox_unique hsF le_rfl le_rfl hg₂Ap hgAp hny₂ hny'g
    subst hxEq; subst hyEq
    rw [natToZF_succ n] at hny'g
    exact (_root_.ZFSet.mem_inter.mp (hsSub (hgAp.2.2 N hN_lt x y hnx'g hny'g))).1

private lemma exists_prefix_omegaSeq_choice (hM : M.IsZFModel) {U X : _root_.ZFSet.{u}}
    (hXF : _root_.ZFSet.IsFunc (Ordinal.omega0 : Ordinal.{u}).toZFSet U X)
    (hne : ∀ n : ℕ, ∀ y, _root_.ZFSet.pair (n : Ordinal.{u}).toZFSet y ∈ X → y ≠ ∅)
    (hUM : U ∈ M) :
    ∀ N : ℕ, ∃ g₀ ∈ M, _root_.ZFSet.IsFunc (N : Ordinal.{u}).toZFSet (_root_.ZFSet.sUnion U) g₀ ∧
      ∀ k < N, ∀ y z, _root_.ZFSet.pair (k : Ordinal.{u}).toZFSet y ∈ X →
        _root_.ZFSet.pair (k : Ordinal.{u}).toZFSet z ∈ g₀ → z ∈ y
  | 0 => ⟨∅, hM.isRudimentaryClosed.empty_mem,
      ⟨_root_.ZFSet.empty_subset _, fun _ hz ↦ by simp at hz⟩,
      fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
  | N + 1 => by
    obtain ⟨g₀, hg₀M, hg₀F, hg₀Mem⟩ := exists_prefix_omegaSeq_choice hM hXF hne hUM N
    let Nu := (N : Ordinal.{u}).toZFSet
    obtain ⟨y_N, hNy_N, hy_N_uniq⟩ := hXF.2 Nu (natToZF_mem_omega0 N)
    have hy_NU : y_N ∈ U := (_root_.ZFSet.pair_mem_prod.mp (hXF.1 hNy_N)).2
    obtain ⟨z_N, hz_N⟩ := exists_mem_of_ne_empty (hne N y_N hNy_N)
    have hz_NM : z_N ∈ M :=
      hM.isTransitiveClass.mem_of_mem (hM.isTransitiveClass.mem_of_mem hUM hy_NU) hz_N
    refine ⟨insert (_root_.ZFSet.pair Nu z_N) g₀,
      IsZFModel.insert_mem hM
        (IsZFModel.pair_mem hM (IsZFModel.natToZFSet_mem hM N) hz_NM) hg₀M,
      (natToZF_succ N).symm ▸
        isFunc_insert_ord (_root_.ZFSet.mem_sUnion.mpr ⟨y_N, hy_NU, hz_N⟩) hg₀F,
      fun k hk y z hky hkz ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact (_root_.ZFSet.mem_insert_iff.mp hkz).elim
        (fun hpeq ↦ absurd (natToZF_inj (_root_.ZFSet.pair_injective hpeq).1) (by omega))
        (hg₀Mem k hlt y z hky)
    · exact (_root_.ZFSet.mem_insert_iff.mp hkz).elim
        (fun hpeq ↦ (_root_.ZFSet.pair_injective hpeq).2 ▸ hy_N_uniq y hky ▸ hz_N)
        fun hpg₀ ↦ (_root_.ZFSet.mem_irrefl Nu (_root_.ZFSet.pair_mem_prod.mp (hg₀F.1 hpg₀)).1).elim

/-- **$\mathrm{DC} \implies \mathrm{AC}_\omega$ in Transitive $\mathrm{ZF}$ Models**: every
transitive $\mathrm{ZF}$-model class satisfying `SatisfiesDependentChoices` also satisfies
`PaperLib.ZFClass.SatisfiesCountableChoice`. -/
theorem IsZFModel.satisfiesCountableChoice_of_satisfiesDependentChoices (hM : M.IsZFModel)
    (hDC : M.SatisfiesDependentChoices) : SatisfiesCountableChoice M := by
  rw [IsZFModel.satisfiesCountableChoice_iff_omegaSeq hM]
  let htr := hM.isTransitiveClass
  let hrud := hM.isRudimentaryClosed
  let ωSet := (Ordinal.omega0 : Ordinal.{u}).toZFSet
  have hωM : ωSet ∈ M := IsZFModel.toZFSet_omega0_mem hM
  intro U hUM X hXM hXF hne
  let W := _root_.ZFSet.sUnion U
  have hWM : W ∈ M := hrud.sUnion_mem hUM
  let S := (ωSet.prod W).sep (fun q ↦ ∃ u ∈ ωSet, ∃ y ∈ U, ∃ z ∈ y,
    q = _root_.ZFSet.pair u z ∧ _root_.ZFSet.pair u y ∈ X)
  have hSM : S ∈ M := (IsClassDefinable.congr (fun _ ↦
    ⟨fun ⟨u, hu, y, hy, z, hzy, hq, hux⟩ ↦ let hyM := htr.mem_of_mem hUM hy
      ⟨⟨u, htr.mem_of_mem hωM hu⟩, hu, ⟨y, hyM⟩, hy, ⟨z, htr.mem_of_mem hyM hzy⟩, hzy, hq, hux⟩,
     fun ⟨u, hu, y, hy, z, hzy, hq, hux⟩ ↦ ⟨u.1, hu, y.1, hy, z.1, hzy, hq, hux⟩⟩) <|
    isClassDefinable_ex_mem hωM <| isClassDefinable_ex_mem hUM <| IsClassDefinable.ex <|
      (IsClassDefinable.of_mem 0 1).and <|
        ((isClassDefinable_isPair htr).relabel ![2, 0, 3]).and
          (isClassDefinable_pairMem_const htr ⟨X, hXM⟩ 2 1)).sep_mem htr
    hM.satisfiesComprehension (hrud.prod_mem hωM hWM)
  have hSne : S ≠ ∅ := by
    obtain ⟨y₀, h0y₀, _⟩ := hXF.2 _ (natToZF_mem_omega0 0)
    have hy₀U := (_root_.ZFSet.pair_mem_prod.mp (hXF.1 h0y₀)).2
    obtain ⟨z₀, hz₀⟩ := exists_mem_of_ne_empty (hne 0 y₀ h0y₀)
    intro hemp
    have hm : _root_.ZFSet.pair ((0 : ℕ) : Ordinal.{u}).toZFSet z₀ ∈ S := _root_.ZFSet.mem_sep.mpr
      ⟨_root_.ZFSet.pair_mem_prod.mpr
          ⟨natToZF_mem_omega0 0, _root_.ZFSet.mem_sUnion.mpr ⟨y₀, hy₀U, hz₀⟩⟩,
        _, natToZF_mem_omega0 0, y₀, hy₀U, z₀, hz₀, rfl, h0y₀⟩
    rw [hemp] at hm; exact _root_.ZFSet.notMem_empty _ hm
  let R := (S.prod S).sep (fun p ↦ ∃ q₁ ∈ S, ∃ q₂ ∈ S, ∃ u₁ z₁ u₂ z₂,
    p = _root_.ZFSet.pair q₁ q₂ ∧ q₁ = _root_.ZFSet.pair u₁ z₁ ∧ q₂ = _root_.ZFSet.pair u₂ z₂ ∧
      u₂ = insert u₁ u₁)
  have hRM : R ∈ M := (IsClassDefinable.congr (fun _ ↦
    ⟨fun ⟨q₁, hq₁, q₂, hq₂, u₁, z₁, u₂, z₂, hp, he₁, he₂, hu⟩ ↦
      let hq₁M := htr.mem_of_mem hSM hq₁; let hq₂M := htr.mem_of_mem hSM hq₂
      ⟨⟨q₁, hq₁M⟩, hq₁, ⟨q₂, hq₂M⟩, hq₂,
        ⟨u₁, _root_.ZFSet.pair_left_mem htr (he₁ ▸ hq₁M)⟩,
        ⟨z₁, _root_.ZFSet.pair_right_mem htr (he₁ ▸ hq₁M)⟩,
        ⟨u₂, _root_.ZFSet.pair_left_mem htr (he₂ ▸ hq₂M)⟩,
        ⟨z₂, _root_.ZFSet.pair_right_mem htr (he₂ ▸ hq₂M)⟩, hp, he₁, he₂, hu⟩,
     fun ⟨q₁, hq₁, q₂, hq₂, u₁, z₁, u₂, z₂, hp, he₁, he₂, hu⟩ ↦
      ⟨q₁.1, hq₁, q₂.1, hq₂, u₁.1, z₁.1, u₂.1, z₂.1, hp, he₁, he₂, hu⟩⟩) <|
    isClassDefinable_ex_mem hSM <| isClassDefinable_ex_mem hSM <|
      IsClassDefinable.ex <| IsClassDefinable.ex <| IsClassDefinable.ex <| IsClassDefinable.ex <|
        ((isClassDefinable_isPair htr).relabel ![5, 4, 6]).and <|
          ((isClassDefinable_isPair htr).relabel ![3, 2, 5]).and <|
            ((isClassDefinable_isPair htr).relabel ![1, 0, 4]).and
              ((isClassDefinable_isInsert htr).relabel ![3, 3, 1])).sep_mem htr
    hM.satisfiesComprehension (hrud.prod_mem hSM hSM)
  have htot : ∀ q ∈ S, ∃ q' ∈ S, _root_.ZFSet.pair q q' ∈ R := fun q hq ↦ by
    obtain ⟨_, u₁, hu₁, _, _, z₁, _, rfl, _⟩ := _root_.ZFSet.mem_sep.mp hq
    obtain ⟨k, rfl⟩ := exists_nat_of_mem_omega0 hu₁
    let u₂ := ((k + 1 : ℕ) : Ordinal.{u}).toZFSet
    obtain ⟨y₂, hu₂y₂, _⟩ := hXF.2 u₂ (natToZF_mem_omega0 (k + 1))
    have hy₂U := (_root_.ZFSet.pair_mem_prod.mp (hXF.1 hu₂y₂)).2
    obtain ⟨z₂, hz₂⟩ := exists_mem_of_ne_empty (hne (k + 1) y₂ hu₂y₂)
    have hq'S : _root_.ZFSet.pair u₂ z₂ ∈ S := _root_.ZFSet.mem_sep.mpr
      ⟨_root_.ZFSet.pair_mem_prod.mpr
          ⟨natToZF_mem_omega0 (k + 1), _root_.ZFSet.mem_sUnion.mpr ⟨y₂, hy₂U, hz₂⟩⟩,
        u₂, natToZF_mem_omega0 (k + 1), y₂, hy₂U, z₂, hz₂, rfl, hu₂y₂⟩
    exact ⟨_root_.ZFSet.pair u₂ z₂, hq'S, _root_.ZFSet.mem_sep.mpr
      ⟨_root_.ZFSet.pair_mem_prod.mpr ⟨hq, hq'S⟩,
        _, hq, _, hq'S, _, z₁, u₂, z₂, rfl, rfl, rfl, natToZF_succ k⟩⟩
  obtain ⟨f, hfM, hfF, hfStep⟩ := hDC S hSM hSne R hRM htot
  obtain ⟨q₀, h0q₀, _⟩ := hfF.2 _ (natToZF_mem_omega0 0)
  obtain ⟨_, u₀, hu₀, _, _, z₀, _, hq₀Eq, _⟩ := _root_.ZFSet.mem_sep.mp
    (_root_.ZFSet.pair_mem_prod.mp (hfF.1 h0q₀)).2
  obtain ⟨n₀, rfl⟩ := exists_nat_of_mem_omega0 hu₀
  have hf_coord : ∀ (m : ℕ) {q : _root_.ZFSet.{u}},
      _root_.ZFSet.pair (m : Ordinal.{u}).toZFSet q ∈ f →
      ∃ z, q = _root_.ZFSet.pair ((n₀ + m : ℕ) : Ordinal.{u}).toZFSet z := fun m ↦ by
    induction m with
    | zero =>
      intro q hmq
      exact ⟨z₀, by simpa using ((hfF.2 _ (natToZF_mem_omega0 0)).unique hmq h0q₀).trans hq₀Eq⟩
    | succ m ih =>
      intro q hmq
      obtain ⟨qm, hmqm, _⟩ := hfF.2 _ (natToZF_mem_omega0 m)
      obtain ⟨_, hqmEq⟩ := ih hmqm
      obtain ⟨_, _, _, _, _, _, _, _, z₂, hpEq, he₁, he₂, hu₂⟩ :=
        _root_.ZFSet.mem_sep.mp (hfStep m qm q hmqm hmq)
      obtain ⟨rfl, rfl⟩ := _root_.ZFSet.pair_injective hpEq
      obtain ⟨rfl, _⟩ := _root_.ZFSet.pair_injective (hqmEq.symm.trans he₁)
      refine ⟨z₂, ?_⟩
      rw [he₂, hu₂, ← natToZF_succ (n₀ + m), show n₀ + m + 1 = n₀ + (m + 1) by omega]
  let g₁ := (ωSet.prod W).sep (fun p ↦ ∃ m ∈ ωSet, _root_.ZFSet.pair m p ∈ f)
  have hg₁M : g₁ ∈ M := (IsClassDefinable.congr
    (fun _ ↦ ⟨fun ⟨m, hm, hp⟩ ↦ ⟨⟨m, htr.mem_of_mem hωM hm⟩, hm, hp⟩,
      fun ⟨m, hm, hp⟩ ↦ ⟨m.1, hm, hp⟩⟩)
    (isClassDefinable_ex_mem hωM (isClassDefinable_pairMem_const htr ⟨f, hfM⟩ 0 1))).sep_mem
    htr hM.satisfiesComprehension (hrud.prod_mem hωM hWM)
  obtain ⟨g₀, hg₀M, hg₀F, hg₀Mem⟩ := exists_prefix_omegaSeq_choice hM hXF hne hUM n₀
  refine ⟨g₀ ∪ g₁, IsZFModel.union_mem hM hg₀M hg₁M, ⟨fun p hp ↦ ?_, fun u hu ↦ ?_⟩,
    fun n y z hny hnz ↦ ?_⟩
  · exact (_root_.ZFSet.mem_union.mp hp).elim
      (fun hp₀ ↦ let ⟨_, hu, _, hz, hpEq⟩ := _root_.ZFSet.mem_prod.mp (hg₀F.1 hp₀)
        hpEq ▸ _root_.ZFSet.pair_mem_prod.mpr
          ⟨(_root_.ZFSet.isOrdinal_toZFSet Ordinal.omega0).isTransitive.mem_trans hu
            (natToZF_mem_omega0 n₀), hz⟩) fun hp₁ ↦ _root_.ZFSet.sep_subset hp₁
  · obtain ⟨n, rfl⟩ := exists_nat_of_mem_omega0 hu
    rcases lt_or_ge n n₀ with hlt | hge
    · obtain ⟨z, hp₀, hzuniq⟩ := hg₀F.2 _
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Nat.cast_lt.mpr hlt))
      refine ⟨z, _root_.ZFSet.mem_union.mpr (Or.inl hp₀), fun z' hz' ↦
        (_root_.ZFSet.mem_union.mp hz').elim (hzuniq z') fun hp₁' ↦ ?_⟩
      obtain ⟨_, m, hm, hmp⟩ := _root_.ZFSet.mem_sep.mp hp₁'
      obtain ⟨j, rfl⟩ := exists_nat_of_mem_omega0 hm
      obtain ⟨_, hzj⟩ := hf_coord j hmp
      have := natToZF_inj (_root_.ZFSet.pair_injective hzj).1; omega
    · let j := n - n₀
      obtain ⟨qj, hjqj, _⟩ := hfF.2 _ (natToZF_mem_omega0 j)
      obtain ⟨z, hqjEq⟩ := hf_coord j hjqj
      rw [Nat.add_sub_of_le hge] at hqjEq
      have hzW := (_root_.ZFSet.pair_mem_prod.mp (_root_.ZFSet.sep_subset (hqjEq ▸
        (_root_.ZFSet.pair_mem_prod.mp (hfF.1 hjqj)).2))).2
      refine ⟨z, _root_.ZFSet.mem_union.mpr (Or.inr (_root_.ZFSet.mem_sep.mpr
        ⟨_root_.ZFSet.pair_mem_prod.mpr ⟨hu, hzW⟩, _, natToZF_mem_omega0 j, hqjEq ▸ hjqj⟩)),
        fun z' hz' ↦ (_root_.ZFSet.mem_union.mp hz').elim (fun hp₀' ↦ ?_) fun hp₁' ↦ ?_⟩
      · have := Nat.cast_lt.mp (Ordinal.toZFSet_mem_toZFSet_iff.mp
          (_root_.ZFSet.pair_mem_prod.mp (hg₀F.1 hp₀')).1); omega
      · obtain ⟨_, m, hm, hmp⟩ := _root_.ZFSet.mem_sep.mp hp₁'
        obtain ⟨j', rfl⟩ := exists_nat_of_mem_omega0 hm
        obtain ⟨_, hzj'⟩ := hf_coord j' hmp
        have := natToZF_inj (_root_.ZFSet.pair_injective hzj').1
        have hjEq : j' = j := by omega
        subst hjEq
        exact (_root_.ZFSet.pair_injective ((hfF.2 _ (natToZF_mem_omega0 j)).unique hmp
          (hqjEq ▸ hjqj))).2
  · refine (_root_.ZFSet.mem_union.mp hnz).elim (fun hp₀ ↦ hg₀Mem n (Nat.cast_lt.mp
      (Ordinal.toZFSet_mem_toZFSet_iff.mp (_root_.ZFSet.pair_mem_prod.mp (hg₀F.1 hp₀)).1))
      y z hny hp₀) fun hp₁ ↦ ?_
    obtain ⟨_, _, _, hmp⟩ := _root_.ZFSet.mem_sep.mp hp₁
    obtain ⟨_, _, _, y', _, _, hzy', hpEq, huy'⟩ :=
      _root_.ZFSet.mem_sep.mp (_root_.ZFSet.pair_mem_prod.mp (hfF.1 hmp)).2
    obtain ⟨rfl, rfl⟩ := _root_.ZFSet.pair_injective hpEq
    exact ((hXF.2 _ (natToZF_mem_omega0 n)).unique huy' hny) ▸ hzy'

/-- **$\mathrm{AC} \implies \mathrm{AC}_\omega$ in Transitive $\mathrm{ZF}$ Models**: every
transitive $\mathrm{ZF}$-model class satisfying `SatisfiesChoice` also satisfies
`PaperLib.ZFClass.SatisfiesCountableChoice`. -/
theorem IsZFModel.satisfiesCountableChoice_of_satisfiesChoice (hM : M.IsZFModel)
    (hAC : M.SatisfiesChoice) : SatisfiesCountableChoice M :=
  IsZFModel.satisfiesCountableChoice_of_satisfiesDependentChoices hM
    (IsZFModel.satisfiesDependentChoices_of_satisfiesChoice hM hAC)

/-- The ambient universe `Set.univ : ZFClass.{u}` satisfies
`PaperLib.ZFClass.SatisfiesCountableChoice`. -/
theorem satisfiesCountableChoice_univ :
    SatisfiesCountableChoice (Set.univ : ZFClass.{u}) :=
  IsZFModel.satisfiesCountableChoice_of_satisfiesDependentChoices
    isZFModel_univ satisfiesDependentChoices_univ

end ImplicationHierarchy

/-! ### 3. Explicit Class Separation Counterexamples -/

section ClassCounterexamples

private def iterSing : ℕ → _root_.ZFSet.{u}
  | 0 => ∅
  | k + 1 => {iterSing k}

private lemma rank_iterSing : ∀ k : ℕ, (iterSing.{u} k).rank = (k : Ordinal.{u})
  | 0 => by simp [iterSing]
  | k + 1 => by
    simp [iterSing, _root_.ZFSet.rank_singleton, rank_iterSing k, Order.succ_eq_add_one]

/-- Explicit witness in `ZFClass.{u}`: there exists a transitive class `M` containing
`(Ordinal.omega0 : Ordinal.{u}).toZFSet` that fails `PaperLib.ZFClass.SatisfiesCountableChoice`. -/
theorem exists_isTransitiveClass_not_satisfiesCountableChoice :
    ∃ M : ZFClass.{u}, M.IsTransitiveClass ∧ (Ordinal.omega0 : Ordinal.{u}).toZFSet ∈ M ∧
      ¬ SatisfiesCountableChoice M := by
  let M : ZFClass.{u} :=
    {z : _root_.ZFSet.{u} | (z.IsOrdinal ∧ z.rank ≤ Ordinal.omega0) ∨ ∃ k ≤ 4, z = iterSing k}
  have htr : M.IsTransitiveClass := fun x hx y hy ↦ by
    rcases hx with ⟨hord, hrk⟩ | ⟨k, hk, rfl⟩
    · exact Or.inl ⟨hord.mem hy, (_root_.ZFSet.rank_lt_of_mem hy).le.trans hrk⟩
    · cases k with
      | zero => exact (_root_.ZFSet.notMem_empty y hy).elim
      | succ m => exact Or.inr ⟨m, by omega, _root_.ZFSet.mem_singleton.mp hy⟩
  have hωM : (Ordinal.omega0 : Ordinal.{u}).toZFSet ∈ M :=
    Or.inl ⟨_root_.ZFSet.isOrdinal_toZFSet _, by simp⟩
  refine ⟨M, htr, hωM, fun hCC ↦ ?_⟩
  let x := iterSing.{u} 2
  have hxM : x ∈ M := Or.inr ⟨2, by omega, rfl⟩
  have hpair11 : _root_.ZFSet.pair (iterSing.{u} 1) (iterSing.{u} 1) = iterSing.{u} 3 := by
    ext z; simp [_root_.ZFSet.pair, iterSing]
  let f := iterSing.{u} 4
  have hfM : f ∈ M := Or.inr ⟨4, by omega, rfl⟩
  have hfeq : f = {_root_.ZFSet.pair (iterSing.{u} 1) (iterSing.{u} 1)} := by
    change {iterSing.{u} 3} = _; rw [← hpair11]
  have h1ω : iterSing.{u} 1 ∈ (Ordinal.omega0 : Ordinal.{u}).toZFSet := by
    have h1eq : ((1 : ℕ) : Ordinal.{u}).toZFSet = iterSing.{u} 1 := by
      simpa [iterSing] using natToZF_succ 0
    exact h1eq ▸ natToZF_mem_omega0 1
  have hfInj : _root_.ZFSet.IsZFInjection x (Ordinal.omega0 : Ordinal.{u}).toZFSet f := by
    refine ⟨⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩, fun a₁ ha₁ a₂ ha₂ _ _ _ ↦
      (_root_.ZFSet.mem_singleton.mp ha₁).trans (_root_.ZFSet.mem_singleton.mp ha₂).symm⟩
    · rw [hfeq] at hp; rw [_root_.ZFSet.mem_singleton.mp hp]
      exact _root_.ZFSet.pair_mem_prod.mpr ⟨_root_.ZFSet.mem_singleton.mpr rfl, h1ω⟩
    · rw [_root_.ZFSet.mem_singleton.mp ha]
      refine ⟨iterSing 1, by rw [hfeq]; exact _root_.ZFSet.mem_singleton.mpr rfl, fun b hb ↦ ?_⟩
      rw [hfeq] at hb; exact (_root_.ZFSet.pair_injective (_root_.ZFSet.mem_singleton.mp hb)).2
  have h0x : (∅ : _root_.ZFSet.{u}) ∉ x := fun h ↦
    _root_.ZFSet.notMem_empty ∅ (_root_.ZFSet.mem_singleton.mp h ▸
      (_root_.ZFSet.mem_singleton.mpr rfl : (∅ : _root_.ZFSet.{u}) ∈ iterSing.{u} 1))
  obtain ⟨c, hcM, hcF, _⟩ :=
    hCC x hxM (isCountableIn_iff.mpr (domIn_iff.mpr ⟨hxM, hωM, f, hfM, hfInj⟩)) h0x
  have hceq : c = {_root_.ZFSet.pair (iterSing.{u} 1) ∅} := by
    obtain ⟨y₀, hy₀c, _⟩ := hcF.2 (iterSing 1) (_root_.ZFSet.mem_singleton.mpr rfl)
    have hy₀_eq : y₀ = ∅ := by
      obtain ⟨b, hbx, hyb⟩ :=
        _root_.ZFSet.mem_sUnion.mp (_root_.ZFSet.pair_mem_prod.mp (hcF.1 hy₀c)).2
      rw [_root_.ZFSet.mem_singleton.mp hbx] at hyb
      exact _root_.ZFSet.mem_singleton.mp hyb
    subst hy₀_eq
    ext p; rw [_root_.ZFSet.mem_singleton]
    refine ⟨fun hp ↦ ?_, fun h ↦ h ▸ hy₀c⟩
    obtain ⟨a, hax, b, hbU, rfl⟩ := _root_.ZFSet.mem_prod.mp (hcF.1 hp)
    obtain ⟨w, hwx, hbw⟩ := _root_.ZFSet.mem_sUnion.mp hbU
    have ha1 : a = iterSing.{u} 1 := _root_.ZFSet.mem_singleton.mp hax
    have hw1 : w = iterSing.{u} 1 := _root_.ZFSet.mem_singleton.mp hwx
    rw [hw1] at hbw
    have hb0 : b = ∅ := _root_.ZFSet.mem_singleton.mp hbw
    rw [ha1, hb0]
  have hcrk : c.rank = (4 : Ordinal.{u}) := by
    rw [hceq, _root_.ZFSet.rank_singleton, _root_.ZFSet.pair, _root_.ZFSet.rank_pair,
      _root_.ZFSet.rank_singleton, _root_.ZFSet.rank_pair, rank_iterSing 1,
      _root_.ZFSet.rank_empty]
    simp [Order.succ_eq_add_one]; norm_num
  rcases hcM with ⟨hord, _⟩ | ⟨k, _, hck⟩
  · have hmem : iterSing.{u} 2 ∈ c := hord.isTransitive.mem_trans
      (by simp [_root_.ZFSet.pair, iterSing]) (hceq ▸ _root_.ZFSet.mem_singleton.mpr rfl)
    have hrk := congrArg _root_.ZFSet.rank (_root_.ZFSet.mem_singleton.mp (hceq ▸ hmem))
    rw [rank_iterSing 2, _root_.ZFSet.pair, _root_.ZFSet.rank_pair, _root_.ZFSet.rank_singleton,
      _root_.ZFSet.rank_pair, rank_iterSing 1, _root_.ZFSet.rank_empty] at hrk
    simp [Order.succ_eq_add_one] at hrk
    norm_num at hrk
  · have hk4 : k = 4 := Nat.cast_injective (by
      have hrk := congrArg _root_.ZFSet.rank hck
      rw [hcrk, rank_iterSing k] at hrk; exact hrk.symm)
    subst hk4
    have hpeq :
        _root_.ZFSet.pair (iterSing.{u} 1) ∅ =
          _root_.ZFSet.pair (iterSing.{u} 1) (iterSing.{u} 1) := by
      have hset : ({_root_.ZFSet.pair (iterSing.{u} 1) ∅} : _root_.ZFSet.{u}) =
          {_root_.ZFSet.pair (iterSing.{u} 1) (iterSing.{u} 1)} :=
        hceq.symm.trans (hck.trans hfeq)
      exact _root_.ZFSet.mem_singleton.mp (hset ▸ _root_.ZFSet.mem_singleton.mpr rfl)
    exact _root_.ZFSet.notMem_empty ∅ ((_root_.ZFSet.pair_injective hpeq).2 ▸
      (_root_.ZFSet.mem_singleton.mpr rfl : (∅ : _root_.ZFSet.{u}) ∈ iterSing.{u} 1))

/-- Stage $V_\omega$ satisfies `PaperLib.ZFClass.SatisfiesCountableChoice` vacuously (as
$\omega \notin V_\omega$), separating class-level `PaperLib.ZFClass.SatisfiesCountableChoice` from
`SatisfiesDependentChoices`. -/
theorem satisfiesCountableChoice_vonNeumann_omega0 :
    SatisfiesCountableChoice (_root_.ZFSet.vonNeumann Ordinal.omega0 : ZFClass.{u}) :=
  fun _ _ hx _ ↦
    let ⟨_, hω, _⟩ := domIn_iff.mp (isCountableIn_iff.mp hx)
    (_root_.ZFSet.self_toZFSet_notMem_vonNeumann Ordinal.omega0 hω).elim

end ClassCounterexamples

end PaperLib.ZFClass
