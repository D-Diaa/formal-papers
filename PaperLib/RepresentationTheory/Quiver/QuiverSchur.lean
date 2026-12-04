module

public import PaperLib.RepresentationTheory.Quiver.PartialFlag
public import PaperLib.RepresentationTheory.HeckeAlgebra.QuiverHecke.ThickIdempotent

/-!
# Integral Quiver Schur Algebras via Parabolic KLR Thick Idempotents

This module develops parabolic Young subgroups, invariant polynomial submodules, parabolic thick
idempotents, parabolic projective KLR modules, and integral quiver Schur algebras $S_\Lambda(Q, d)$
attached to quiver compositions `PaperLib.RepresentationTheory.QuiverComposition d`:

1. **Composition residue words and parabolic Young invariants**:
   - `PaperLib.RepresentationTheory.compWordList`, `PaperLib.RepresentationTheory.compWord`, and
     `PaperLib.RepresentationTheory.compWord_mem_weightFiber`: canonical residue words
     `compWord c` in the KLR weight fiber `QuiverHecke.weightFiber (Quiver.totalDim d) d`.
   - `PaperLib.RepresentationTheory.compStepBlock`,
     `PaperLib.RepresentationTheory.parabolicYoungSubgroup`, and
     `PaperLib.RepresentationTheory.parabolicInvariantSubmodule`: parabolic Young stabilizer `W_c`
     and $W_c$-invariant polynomial submodule modeling Levi equivariant cohomology
     $H^*_{L_c}(\mathrm{pt}; \Lambda)$.
2. **Parabolic thick idempotents and projective KLR modules**:
   - `PaperLib.RepresentationTheory.parabolicStaircasePoly` and
     `PaperLib.RepresentationTheory.parabolicIdemp`: parabolic staircase polynomial $\Delta_c$ and
     thick idempotent $e_c \in e(\mathbf{i}_c) H_n(\Lambda, Q) e(\mathbf{i}_c)$ formed as the
     commuting product of block nil-Hecke thick idempotents from
     `PaperLib.RepresentationTheory.HeckeAlgebra.QuiverHecke.ThickIdempotent`.
   - `PaperLib.RepresentationTheory.parabolicProjectiveModule`: the parabolic projective left
     $H_n(\Lambda, Q)$-module $P(c) = H_n(\Lambda, Q) \cdot e_c$, together with its exact
     non-collapse criterion `e_compWord_mem_parabolicProjectiveModule_iff` and strict inclusion
     `parabolicProjectiveModule_lt_e_of_ne_bot`.
3. **Integral quiver Schur algebras (`PaperLib.RepresentationTheory.QuiverSchurAlgebra`)**:
   - `PaperLib.RepresentationTheory.ParabolicKLRModule` and
     `PaperLib.RepresentationTheory.QuiverSchurAlgebra`: realization of
     $S_\Lambda(Q, d) = \mathrm{End}_{H_n(\Lambda, Q)}(\prod_c H_n(\Lambda, Q) \cdot e_c)$,
     orthogonal composition idempotents `schurIdemp c`, unconditional `[Nontrivial]` theorem, and
     faithful embedding `symmPolyEnd` of `parabolicInvariantSubmodule Λ c` into
     `QuiverSchurAlgebra Λ Q d`.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.RepresentationTheory.compWordList`, `PaperLib.RepresentationTheory.compWord`
- `PaperLib.RepresentationTheory.stepBlockList`, `PaperLib.RepresentationTheory.compStepBlock`,
  `PaperLib.RepresentationTheory.parabolicYoungSubgroup`,
  `PaperLib.RepresentationTheory.parabolicInvariantSubmodule`
- `PaperLib.RepresentationTheory.QuiverPolyModule`
- `PaperLib.RepresentationTheory.parabolicStaircasePoly`,
  `PaperLib.RepresentationTheory.parabolicIdemp`,
  `PaperLib.RepresentationTheory.parabolicProjectiveModule`
- `PaperLib.RepresentationTheory.ParabolicKLRModule`,
  `PaperLib.RepresentationTheory.QuiverSchurAlgebra`,
  `PaperLib.RepresentationTheory.QuiverSchurAlgebra.schurIdemp`,
  `PaperLib.RepresentationTheory.QuiverSchurAlgebra.symmPolyEnd`

## Main results

- `PaperLib.RepresentationTheory.compWord_mem_weightFiber`,
  `PaperLib.RepresentationTheory.snd_compStepBlock`,
  `PaperLib.RepresentationTheory.nonempty_quiverComposition`
- `PaperLib.RepresentationTheory.mem_parabolicYoungSubgroup_iff`,
  `PaperLib.RepresentationTheory.mem_parabolicInvariantSubmodule_iff`,
  `PaperLib.RepresentationTheory.one_mem_parabolicInvariantSubmodule`
- `PaperLib.RepresentationTheory.isIdempotentElem_parabolicIdemp`,
  `PaperLib.RepresentationTheory.polyRep_parabolicIdemp_staircase`,
  `PaperLib.RepresentationTheory.parabolicIdemp_ne_zero`,
  `PaperLib.RepresentationTheory.commute_parabolicIdemp_dotAlgHom`
- `PaperLib.RepresentationTheory.mem_parabolicProjectiveModule_iff`,
  `PaperLib.RepresentationTheory.e_compWord_mem_parabolicProjectiveModule_iff`,
  `PaperLib.RepresentationTheory.parabolicProjectiveModule_lt_e_of_ne_bot`
- `PaperLib.RepresentationTheory.QuiverSchurAlgebra.schurIdemp_apply_self`,
  `PaperLib.RepresentationTheory.QuiverSchurAlgebra.schurIdemp_apply_of_ne`,
  `PaperLib.RepresentationTheory.QuiverSchurAlgebra.schurIdemp_mul_self`,
  `PaperLib.RepresentationTheory.QuiverSchurAlgebra.schurIdemp_mul_of_ne`,
  `PaperLib.RepresentationTheory.QuiverSchurAlgebra.isIdempotentElem_schurIdemp`,
  `PaperLib.RepresentationTheory.QuiverSchurAlgebra.schurIdemp_ne_zero`,
  `PaperLib.RepresentationTheory.QuiverSchurAlgebra.nontrivial`,
  `PaperLib.RepresentationTheory.QuiverSchurAlgebra.symmPolyEnd_injective`

## References

- M. Khovanov and A. D. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Representation Theory **13** (2009), 309–347, DOI: `10.1090/s1088-4165-09-00346-x`.
- C. Stroppel and B. Webster, *Quiver Schur algebras and q-Fock space*, preprint,
  `arXiv:1110.1115`, 2011.
- N. Chriss and V. Ginzburg, *Representation Theory and Complex Geometry*, Birkhäuser Boston, 2009,
  DOI: `10.1007/978-0-8176-4938-8`.
- M. Auslander, I. Reiten, and S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  Studies in Advanced Mathematics **36**, Cambridge University Press, 1995,
  DOI: `10.1017/cbo9780511623608`.
-/

public section

namespace PaperLib.RepresentationTheory

open PaperLib.QuiverHecke

section QuiverSchurAlgebra

private lemma totalDim_list_sum' {V : Type*} [Fintype V] (l : List (V → ℕ)) :
    _root_.Quiver.totalDim l.sum = (l.map _root_.Quiver.totalDim).sum := by
  induction l with
  | nil => simp [_root_.Quiver.totalDim_def]
  | cons a t ih =>
    rw [List.sum_cons, _root_.Quiver.totalDim_add, List.map_cons, List.sum_cons, ih]

/-- Word list obtained by concatenating `s i` copies of vertex `i` in `LinearOrder` across each
step `s` of `c : QuiverComposition d`. -/
def compWordList {V : Type*} [Fintype V] [LinearOrder V] {d : V → ℕ}
    (c : QuiverComposition d) : List V :=
  c.steps.flatMap fun s ↦
    ((Finset.univ : Finset V).sort (· ≤ ·)).flatMap fun i ↦ List.replicate (s i) i

/-- Definitional unfolding of `PaperLib.RepresentationTheory.compWordList`. -/
theorem compWordList_def {V : Type*} [Fintype V] [LinearOrder V] {d : V → ℕ}
    (c : QuiverComposition d) :
    compWordList c =
      c.steps.flatMap fun s ↦
        ((Finset.univ : Finset V).sort (· ≤ ·)).flatMap fun i ↦ List.replicate (s i) i := by
  rfl

private lemma length_flatMap_replicate {V : Type*} [Fintype V] [LinearOrder V] (s : V → ℕ) :
    (((Finset.univ : Finset V).sort (· ≤ ·)).flatMap fun i ↦ List.replicate (s i) i).length =
      _root_.Quiver.totalDim s := by
  rw [List.length_flatMap]
  simp only [List.length_replicate]
  have hperm := Finset.sort_perm_toList (Finset.univ : Finset V) (· ≤ ·)
  rw [(hperm.map s).sum_eq, _root_.Quiver.totalDim_apply, ← Finset.sum_map_toList]

private lemma length_compWordList {V : Type*} [Fintype V] [LinearOrder V] {d : V → ℕ}
    (c : QuiverComposition d) :
    (compWordList c).length = _root_.Quiver.totalDim d := by
  rw [compWordList, List.length_flatMap]
  simp_rw [length_flatMap_replicate]
  rw [← totalDim_list_sum', c.sum_eq]

private lemma count_flatMap_replicate {V : Type*} [Fintype V] [LinearOrder V]
    [DecidableEq V] (s : V → ℕ) (v : V) :
    (((Finset.univ : Finset V).sort (· ≤ ·)).flatMap fun i ↦ List.replicate (s i) i).count v =
      s v := by
  have hnodup : ((Finset.univ : Finset V).sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  have hmem : v ∈ (Finset.univ : Finset V).sort (· ≤ ·) :=
    (Finset.mem_sort _).mpr (Finset.mem_univ v)
  have haux : ∀ (l : List V), l.Nodup → v ∈ l →
      (l.flatMap fun i ↦ List.replicate (s i) i).count v = s v := by
    intro l hnd hm
    induction l with
    | nil => simp at hm
    | cons a t ih =>
      rw [List.flatMap_cons, List.count_append]
      rcases List.nodup_cons.mp hnd with ⟨hat, htnodup⟩
      rcases List.mem_cons.mp hm with rfl | hvt
      · have ht0 : (t.flatMap fun i ↦ List.replicate (s i) i).count v = 0 := by
          rw [List.count_eq_zero]
          intro hv
          obtain ⟨i, hi, hiv⟩ := List.mem_flatMap.mp hv
          exact hat ((List.eq_of_mem_replicate hiv).symm ▸ hi)
        rw [ht0, add_zero, List.count_replicate, beq_self_eq_true, ite_eq_left rfl]
      · have ha0 : (List.replicate (s a) a).count v = 0 := by
          rw [List.count_replicate, ite_eq_right (by
            intro hbeq; rw [beq_iff_eq] at hbeq; exact hat (hbeq ▸ hvt))]
        rw [ha0, zero_add]
        exact ih htnodup hvt
  exact haux _ hnodup hmem

private lemma count_compWordList {V : Type*} [Fintype V] [LinearOrder V] [DecidableEq V]
    {d : V → ℕ} (c : QuiverComposition d) (v : V) :
    (compWordList c).count v = d v := by
  rw [compWordList, List.count_flatMap, List.map_congr_left (fun s _ ↦ by
    change (((Finset.univ : Finset V).sort (· ≤ ·)).flatMap
      fun i ↦ List.replicate (s i) i).count v = s v
    exact count_flatMap_replicate s v)]
  exact c.sum_steps_apply v

/-- Canonical residue word `compWord c : Fin (totalDim d) → V` attached to a composition
`c : QuiverComposition d`. -/
def compWord {V : Type*} [Fintype V] [LinearOrder V] {d : V → ℕ}
    (c : QuiverComposition d) : Fin (_root_.Quiver.totalDim d) → V :=
  fun k ↦ (compWordList c)[k.val]'(by rw [length_compWordList]; exact k.isLt)

/-- Definitional unfolding of `PaperLib.RepresentationTheory.compWord`. -/
theorem compWord_def {V : Type*} [Fintype V] [LinearOrder V] {d : V → ℕ}
    (c : QuiverComposition d) (k : Fin (_root_.Quiver.totalDim d)) :
    compWord c k = (compWordList c)[k.val]'(by rw [length_compWordList]; exact k.isLt) := by
  rfl

/-- The residue word `compWord c` lies in the weight fiber
`QuiverHecke.weightFiber (totalDim d) d`. -/
theorem compWord_mem_weightFiber {V : Type*} [Fintype V] [LinearOrder V] {d : V → ℕ}
    (c : QuiverComposition d) :
    compWord c ∈ QuiverHecke.weightFiber (_root_.Quiver.totalDim d) d := by
  classical
  rw [QuiverHecke.mem_weightFiber_iff]
  ext v
  rw [QuiverHecke.wordWeight_apply]
  have hlen : (compWordList c).length = _root_.Quiver.totalDim d := length_compWordList c
  have hcount : (compWordList c).count v =
      ((Finset.univ : Finset (Fin (compWordList c).length)).filter fun m ↦
        (compWordList c)[m.val] = v).card := by
    have haux : ∀ l : List V, l.count v =
        ((Finset.univ : Finset (Fin l.length)).filter fun m ↦ l[m.val] = v).card := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        rw [List.count_cons, ih, Fin.univ_succ, Finset.filter_cons]
        by_cases ha : a = v
        · subst ha
          have h0 : (a :: t)[(0 : Fin (t.length + 1)).val] = a := rfl
          simp only [h0, ↓reduceIte, beq_self_eq_true, Finset.card_cons, Finset.filter_map,
            Finset.card_map]
          rfl
        · have h0 : ¬ ((a :: t)[(0 : Fin (t.length + 1)).val] = v) := ha
          have hne : (a == v) = false := beq_false_of_ne ha
          simp only [h0, ↓reduceIte, hne, Bool.false_eq_true, Finset.filter_map, Finset.card_map,
            add_zero]
          rfl
    exact haux (compWordList c)
  rw [← count_compWordList c v, hcount]
  refine Finset.card_equiv (Fin.castOrderIso hlen.symm).toEquiv fun m ↦ ?_
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, compWord_def]
  rfl

/-- Auxiliary block list recording `(step, vertex)` pairs along `c : QuiverComposition d`. -/
def stepBlockList {V : Type*} [Fintype V] [LinearOrder V] {d : V → ℕ}
    (c : QuiverComposition d) : List (Fin c.steps.length × V) :=
  (List.finRange c.steps.length).flatMap fun m ↦
    (((Finset.univ : Finset V).sort (· ≤ ·)).flatMap fun i ↦ List.replicate (c.steps[m] i) i).map
      fun i ↦ (m, i)

/-- Definitional unfolding of `PaperLib.RepresentationTheory.stepBlockList`. -/
theorem stepBlockList_def {V : Type*} [Fintype V] [LinearOrder V] {d : V → ℕ}
    (c : QuiverComposition d) :
    stepBlockList c =
      (List.finRange c.steps.length).flatMap fun m ↦
        (((Finset.univ : Finset V).sort (· ≤ ·)).flatMap
          fun i ↦ List.replicate (c.steps[m] i) i).map fun i ↦ (m, i) := by
  rfl

private lemma length_stepBlockList {V : Type*} [Fintype V] [LinearOrder V] {d : V → ℕ}
    (c : QuiverComposition d) :
    (stepBlockList c).length = _root_.Quiver.totalDim d := by
  rw [stepBlockList, List.length_flatMap]
  simp_rw [List.length_map, length_flatMap_replicate]
  have hmap : ((List.finRange c.steps.length).map fun m ↦ _root_.Quiver.totalDim c.steps[m]) =
      c.steps.map _root_.Quiver.totalDim := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp
  rw [hmap, ← totalDim_list_sum', c.sum_eq]

/-- Block partition map `Fin (totalDim d) → Fin c.steps.length × V` recording the step index and
vertex residue of each strand for `c : QuiverComposition d`. -/
def compStepBlock {V : Type*} [Fintype V] [LinearOrder V] {d : V → ℕ}
    (c : QuiverComposition d) (k : Fin (_root_.Quiver.totalDim d)) :
    Fin c.steps.length × V :=
  (stepBlockList c)[k.val]'(by rw [length_stepBlockList]; exact k.isLt)

/-- Definitional unfolding of `PaperLib.RepresentationTheory.compStepBlock`. -/
theorem compStepBlock_def {V : Type*} [Fintype V] [LinearOrder V] {d : V → ℕ}
    (c : QuiverComposition d) (k : Fin (_root_.Quiver.totalDim d)) :
    compStepBlock c k =
      (stepBlockList c)[k.val]'(by rw [length_stepBlockList]; exact k.isLt) := by
  rfl

private lemma map_snd_stepBlockList {V : Type*} [Fintype V] [LinearOrder V] {d : V → ℕ}
    (c : QuiverComposition d) :
    (stepBlockList c).map Prod.snd = compWordList c := by
  rw [stepBlockList, compWordList, List.map_flatMap]
  simp only [List.map_map, Function.comp_def, List.map_id']
  have hsteps : c.steps = (List.finRange c.steps.length).map fun m ↦ c.steps[m] := by
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp
  conv_rhs => rw [hsteps, List.flatMap_map]

/-- The second component of `compStepBlock c k` agrees with the residue `compWord c k`. -/
@[simp, grind =]
theorem snd_compStepBlock {V : Type*} [Fintype V] [LinearOrder V] {d : V → ℕ}
    (c : QuiverComposition d) (k : Fin (_root_.Quiver.totalDim d)) :
    (compStepBlock c k).2 = compWord c k := by
  have hk : k.val < (stepBlockList c).length := by rw [length_stepBlockList]; exact k.isLt
  have h := congrArg (fun l : List V ↦ l[k.val]?) (map_snd_stepBlockList c)
  rw [List.getElem?_map, List.getElem?_eq_getElem hk,
    List.getElem?_eq_getElem (by rw [length_compWordList]; exact k.isLt)] at h
  exact Option.some.inj h

/-- Parabolic Young subgroup `W_c ≤ Perm (Fin (totalDim d))` stabilizing the `(step, vertex)`
block partition `compStepBlock c` (`PaperLib.Equiv.Perm.blockStabilizerSubgroup`). -/
def parabolicYoungSubgroup {V : Type*} [Fintype V] [LinearOrder V] {d : V → ℕ}
    (c : QuiverComposition d) : Subgroup (Equiv.Perm (Fin (_root_.Quiver.totalDim d))) :=
  PaperLib.Equiv.Perm.blockStabilizerSubgroup (compStepBlock c)

/-- Definitional unfolding of `PaperLib.RepresentationTheory.parabolicYoungSubgroup`. -/
theorem parabolicYoungSubgroup_def {V : Type*} [Fintype V] [LinearOrder V] {d : V → ℕ}
    (c : QuiverComposition d) :
    parabolicYoungSubgroup c = PaperLib.Equiv.Perm.blockStabilizerSubgroup (compStepBlock c) := by
  rfl

/-- Membership characterization for `PaperLib.RepresentationTheory.parabolicYoungSubgroup`. -/
@[grind =]
theorem mem_parabolicYoungSubgroup_iff {V : Type*} [Fintype V] [LinearOrder V] {d : V → ℕ}
    {c : QuiverComposition d} {w : Equiv.Perm (Fin (_root_.Quiver.totalDim d))} :
    w ∈ parabolicYoungSubgroup c ↔ ∀ k, compStepBlock c (w k) = compStepBlock c k := by
  rw [parabolicYoungSubgroup_def, PaperLib.Equiv.Perm.mem_blockStabilizerSubgroup_iff]

/-- `Λ`-submodule of `W_c`-invariant polynomials in `MvPolynomial (Fin (totalDim d)) Λ`,
modeling the Levi equivariant cohomology `H^*_{L_c}(pt; Λ)`. -/
def parabolicInvariantSubmodule (Λ : Type*) [CommRing Λ] {V : Type*} [Fintype V] [LinearOrder V]
    {d : V → ℕ} (c : QuiverComposition d) :
    Submodule Λ (MvPolynomial (Fin (_root_.Quiver.totalDim d)) Λ) where
  carrier := {f | ∀ w ∈ parabolicYoungSubgroup c, MvPolynomial.rename w f = f}
  zero_mem' w _ := map_zero _
  add_mem' {f g} hf hg w hw := by rw [map_add, hf w hw, hg w hw]
  smul_mem' r {f} hf w hw := by rw [map_smul, hf w hw]

/-- Membership characterization for
`PaperLib.RepresentationTheory.parabolicInvariantSubmodule`. -/
@[grind =]
theorem mem_parabolicInvariantSubmodule_iff {Λ : Type*} [CommRing Λ] {V : Type*} [Fintype V]
    [LinearOrder V] {d : V → ℕ} {c : QuiverComposition d}
    {f : MvPolynomial (Fin (_root_.Quiver.totalDim d)) Λ} :
    f ∈ parabolicInvariantSubmodule Λ c ↔
      ∀ w ∈ parabolicYoungSubgroup c, MvPolynomial.rename w f = f := by
  rfl

/-- Constant polynomials (in particular `1`) lie in `parabolicInvariantSubmodule Λ c`. -/
theorem one_mem_parabolicInvariantSubmodule (Λ : Type*) [CommRing Λ] {V : Type*} [Fintype V]
    [LinearOrder V] {d : V → ℕ} (c : QuiverComposition d) :
    (1 : MvPolynomial (Fin (_root_.Quiver.totalDim d)) Λ) ∈ parabolicInvariantSubmodule Λ c :=
  fun _ _ ↦ map_one _

/-- Every dimension vector `d : V → ℕ` admits at least one quiver composition (`[]` when `d = 0`
and `[d]` when `d ≠ 0`). -/
theorem nonempty_quiverComposition {V : Type*} (d : V → ℕ) :
    Nonempty (QuiverComposition d) := by
  by_cases hd : d = 0
  · exact ⟨{ steps := [], step_ne_zero := by simp, sum_eq := hd.symm }⟩
  · exact ⟨{ steps := [d], step_ne_zero := by simp [hd], sum_eq := by simp }⟩

/-- Type synonym carrying the Rouquier polynomial module structure over
`QuiverHeckeAlgebra Λ Q n`. -/
abbrev QuiverPolyModule (Λ : Type*) [CommRing Λ] {V : Type*}
    (_Q : Matrix V V (MvPolynomial (Fin 2) Λ)) (n : ℕ) : Type _ :=
  (Fin n → V) → MvPolynomial (Fin n) Λ

namespace QuiverPolyModule

variable {Λ : Type*} [CommRing Λ] {V : Type*} [Fintype V] [LinearOrder V]
  {Q : Matrix V V (MvPolynomial (Fin 2) Λ)}
  [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] {n : ℕ}

/-- Left `QuiverHeckeAlgebra Λ Q n`-module structure on `QuiverPolyModule Λ Q n` induced by
`QuiverHeckeAlgebra.polyRep Λ Q n`. -/
noncomputable instance instModuleQuiverHecke :
    Module (QuiverHeckeAlgebra Λ Q n) (QuiverPolyModule Λ Q n) :=
  Module.compHom ((Fin n → V) → MvPolynomial (Fin n) Λ)
    (QuiverHeckeAlgebra.polyRep Λ Q n).toRingHom

noncomputable instance instIsScalarTower :
    IsScalarTower Λ (QuiverHeckeAlgebra Λ Q n) (QuiverPolyModule Λ Q n) where
  smul_assoc r a v := by
    change QuiverHeckeAlgebra.polyRep Λ Q n (r • a) v =
      r • QuiverHeckeAlgebra.polyRep Λ Q n a v
    rw [map_smul, LinearMap.smul_apply]

noncomputable instance instSMulCommClass :
    SMulCommClass (QuiverHeckeAlgebra Λ Q n) Λ (QuiverPolyModule Λ Q n) where
  smul_comm a r v := by
    change QuiverHeckeAlgebra.polyRep Λ Q n a (r • v) =
      r • QuiverHeckeAlgebra.polyRep Λ Q n a v
    rw [LinearMap.map_smul]

end QuiverPolyModule

/-! ### Contiguous Monochromatic Block Decomposition -/

section BlockDecomposition

private def compBlockKeys {V : Type*} [Fintype V] [LinearOrder V] {d : V → ℕ}
    (c : QuiverComposition d) : List (Fin c.steps.length × V) :=
  (List.finRange c.steps.length).flatMap fun m ↦
    ((Finset.univ : Finset V).sort (· ≤ ·)).map fun i ↦ (m, i)

private lemma nodup_compBlockKeys {V : Type*} [Fintype V] [LinearOrder V] {d : V → ℕ}
    (c : QuiverComposition d) : (compBlockKeys c).Nodup := by
  rw [compBlockKeys, List.nodup_flatMap]
  refine ⟨fun m _ ↦ (Finset.sort_nodup _ _).map (fun i j hij ↦ (Prod.mk.inj hij).2), ?_⟩
  refine (List.nodup_finRange c.steps.length).imp_of_mem ?_
  intro m₁ m₂ _ _ hne p hp₁ hp₂
  obtain ⟨i₁, _, rfl⟩ := List.mem_map.mp hp₁
  obtain ⟨i₂, _, h2⟩ := List.mem_map.mp hp₂
  exact hne (Prod.mk.inj h2).1.symm

private def compBlockSizes {V : Type*} [Fintype V] [LinearOrder V] {d : V → ℕ}
    (c : QuiverComposition d) : List ℕ :=
  (compBlockKeys c).map fun p ↦ c.steps[p.1] p.2

private lemma stepBlockList_eq_flatMap_compBlockKeys {V : Type*} [Fintype V] [LinearOrder V]
    {d : V → ℕ} (c : QuiverComposition d) :
    stepBlockList c =
      (compBlockKeys c).flatMap fun p ↦ List.replicate (c.steps[p.1] p.2) p := by
  rw [stepBlockList, compBlockKeys, List.flatMap_assoc]
  congr 1; funext m
  rw [List.flatMap_map, List.map_flatMap]
  congr 1; funext i; simp [List.map_replicate]

private lemma sum_compBlockSizes {V : Type*} [Fintype V] [LinearOrder V] {d : V → ℕ}
    (c : QuiverComposition d) :
    (compBlockSizes c).sum = _root_.Quiver.totalDim d := by
  rw [← length_stepBlockList c, stepBlockList_eq_flatMap_compBlockKeys, List.length_flatMap]
  simp [compBlockSizes]

private def blockOffset {V : Type*} [Fintype V] [LinearOrder V] {d : V → ℕ}
    (c : QuiverComposition d) (b : Fin (compBlockSizes c).length) : ℕ :=
  ((compBlockSizes c).take b.val).sum

private def blockSize {V : Type*} [Fintype V] [LinearOrder V] {d : V → ℕ}
    (c : QuiverComposition d) (b : Fin (compBlockSizes c).length) : ℕ :=
  (compBlockSizes c)[b.val]

private lemma blockOffset_add_blockSize_le {V : Type*} [Fintype V] [LinearOrder V] {d : V → ℕ}
    (c : QuiverComposition d) (b : Fin (compBlockSizes c).length) :
    blockOffset c b + blockSize c b ≤ _root_.Quiver.totalDim d := by
  rw [← sum_compBlockSizes c, blockOffset, blockSize]
  have htake : (compBlockSizes c).take (b.val + 1) =
      (compBlockSizes c).take b.val ++ [(compBlockSizes c)[b.val]] :=
    List.take_succ_eq_append_getElem b.isLt
  have hsum : ((compBlockSizes c).take (b.val + 1)).sum =
      ((compBlockSizes c).take b.val).sum + (compBlockSizes c)[b.val] := by
    rw [htake, List.sum_append, List.sum_singleton]
  rw [← hsum]
  have hsplit := List.take_append_drop (b.val + 1) (compBlockSizes c)
  conv_rhs => rw [← hsplit, List.sum_append]
  exact Nat.le_add_right _ _

private lemma blockOffset_add_blockSize_le_of_lt {V : Type*} [Fintype V] [LinearOrder V]
    {d : V → ℕ} (c : QuiverComposition d) {b₁ b₂ : Fin (compBlockSizes c).length}
    (h : b₁ < b₂) :
    blockOffset c b₁ + blockSize c b₁ ≤ blockOffset c b₂ := by
  rw [blockOffset, blockSize, blockOffset]
  have htake : (compBlockSizes c).take (b₁.val + 1) =
      (compBlockSizes c).take b₁.val ++ [(compBlockSizes c)[b₁.val]] :=
    List.take_succ_eq_append_getElem b₁.isLt
  have hsum : ((compBlockSizes c).take (b₁.val + 1)).sum =
      ((compBlockSizes c).take b₁.val).sum + (compBlockSizes c)[b₁.val] := by
    rw [htake, List.sum_append, List.sum_singleton]
  rw [← hsum]
  have hle : b₁.val + 1 ≤ b₂.val := h
  have hprefix : (compBlockSizes c).take (b₁.val + 1) <+: (compBlockSizes c).take b₂.val := by
    rw [← min_eq_left hle, ← List.take_take]
    exact List.take_prefix _ _
  obtain ⟨t, ht⟩ := hprefix
  rw [← ht, List.sum_append]
  exact Nat.le_add_right _ _

private lemma flatMap_replicate_getElem {α : Type*} (keys : List α) (sz : α → ℕ)
    (b : Fin keys.length) (j : Fin (sz keys[b.val]))
    (hidx : ((keys.map sz).take b.val).sum + j.val <
      (keys.flatMap fun p ↦ List.replicate (sz p) p).length) :
    (keys.flatMap fun p ↦ List.replicate (sz p) p)[
      ((keys.map sz).take b.val).sum + j.val]'hidx = keys[b.val] := by
  induction keys with
  | nil => exact Fin.elim0 b
  | cons a t ih =>
    cases b using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, List.take_zero, List.sum_nil, zero_add, List.getElem_cons_zero,
        List.flatMap_cons] at hidx ⊢
      rw [List.getElem_append_left (by simp only [List.length_replicate]; exact j.isLt),
        List.getElem_replicate]
    | succ b' =>
      have hsum_eq : ((a :: t).map sz).take b'.succ.val =
          sz a :: (t.map sz).take b'.val := by simp
      have hidx' : sz a + ((t.map sz).take b'.val).sum + j.val <
          (List.replicate (sz a) a ++
            t.flatMap fun p ↦ List.replicate (sz p) p).length := by
        simpa [hsum_eq, List.flatMap_cons, add_assoc] using hidx
      have hsub : sz a + ((t.map sz).take b'.val).sum + j.val -
          (List.replicate (sz a) a).length =
          ((t.map sz).take b'.val).sum + j.val := by
        rw [List.length_replicate]; omega
      have hlen : ((t.map sz).take b'.val).sum + j.val <
          (t.flatMap fun p ↦ List.replicate (sz p) p).length := by
        rw [List.length_append, List.length_replicate] at hidx'
        omega
      trans (List.replicate (sz a) a ++
        t.flatMap fun p ↦ List.replicate (sz p) p)[
          sz a + ((t.map sz).take b'.val).sum + j.val]'hidx'
      · simp [List.flatMap_cons, add_assoc]
      rw [List.getElem_append_right (by rw [List.length_replicate]; omega)]
      trans (t.flatMap fun p ↦ List.replicate (sz p) p)[
          ((t.map sz).take b'.val).sum + j.val]'hlen
      · simp_rw [hsub]
      · exact ih b' j hlen

private lemma compStepBlock_blockOffset_add {V : Type*} [Fintype V] [LinearOrder V] {d : V → ℕ}
    (c : QuiverComposition d) (b : Fin (compBlockSizes c).length)
    (j : Fin (blockSize c b)) :
    compStepBlock c
        ⟨blockOffset c b + j.val,
          lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) (blockOffset_add_blockSize_le c b)⟩ =
      (compBlockKeys c)[b.val]'(by simpa [compBlockSizes] using b.isLt) := by
  rw [compStepBlock_def]
  have hb : b.val < (compBlockKeys c).length := by simpa [compBlockSizes] using b.isLt
  have hj' : j.val < c.steps[(compBlockKeys c)[b.val].1] (compBlockKeys c)[b.val].2 := by
    simpa [blockSize, compBlockSizes] using j.isLt
  have hrep := flatMap_replicate_getElem (compBlockKeys c) (fun p ↦ c.steps[p.1] p.2)
    ⟨b.val, hb⟩ ⟨j.val, hj'⟩
    (by
      rw [← stepBlockList_eq_flatMap_compBlockKeys, length_stepBlockList]
      exact lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) (blockOffset_add_blockSize_le c b))
  simpa [stepBlockList_eq_flatMap_compBlockKeys, blockOffset, compBlockSizes] using hrep

private lemma compWord_blockOffset_add {V : Type*} [Fintype V] [LinearOrder V] {d : V → ℕ}
    (c : QuiverComposition d) (b : Fin (compBlockSizes c).length)
    (j : Fin (blockSize c b)) :
    compWord c
        ⟨blockOffset c b + j.val,
          lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) (blockOffset_add_blockSize_le c b)⟩ =
      ((compBlockKeys c)[b.val]'(by simpa [compBlockSizes] using b.isLt)).2 := by
  rw [← snd_compStepBlock, compStepBlock_blockOffset_add]

private lemma exists_block_of_lt_sum (L : List ℕ) {k : ℕ} (hk : k < L.sum) :
    ∃ (b : Fin L.length) (j : Fin L[b.val]), k = (L.take b.val).sum + j.val := by
  induction L generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    rw [List.sum_cons] at hk
    by_cases hka : k < a
    · exact ⟨0, ⟨k, hka⟩, by simp⟩
    · have hk' : k - a < t.sum := by omega
      obtain ⟨b, j, hb⟩ := ih hk'
      refine ⟨b.succ, j, ?_⟩
      simp only [Fin.val_succ, List.take_succ_cons, List.sum_cons]
      omega

private lemma parabolicYoungSubgroup_eq_bot_iff {V : Type*} [Fintype V] [LinearOrder V]
    {d : V → ℕ} (c : QuiverComposition d) :
    parabolicYoungSubgroup c = ⊥ ↔ ∀ b : Fin (compBlockSizes c).length, blockSize c b ≤ 1 := by
  constructor
  · intro hbot b
    by_contra hlt
    push Not at hlt
    have h0 : blockOffset c b < _root_.Quiver.totalDim d :=
      lt_of_lt_of_le (by omega : blockOffset c b < blockOffset c b + blockSize c b)
        (blockOffset_add_blockSize_le c b)
    have h1 : blockOffset c b + 1 < _root_.Quiver.totalDim d :=
      lt_of_lt_of_le (by omega : blockOffset c b + 1 < blockOffset c b + blockSize c b)
        (blockOffset_add_blockSize_le c b)
    let k₀ : Fin (_root_.Quiver.totalDim d) := ⟨blockOffset c b, h0⟩
    let k₁ : Fin (_root_.Quiver.totalDim d) := ⟨blockOffset c b + 1, h1⟩
    have hne : k₀ ≠ k₁ := by
      intro h; have hv := congrArg Fin.val h; dsimp only [k₀, k₁] at hv; omega
    let w : Equiv.Perm (Fin (_root_.Quiver.totalDim d)) := Equiv.swap k₀ k₁
    have hw_mem : w ∈ parabolicYoungSubgroup c := by
      rw [mem_parabolicYoungSubgroup_iff]
      intro k
      have hk0 : compStepBlock c k₀ =
          (compBlockKeys c)[b.val]'(by simpa [compBlockSizes] using b.isLt) := by
        simpa [k₀] using compStepBlock_blockOffset_add c b ⟨0, by omega⟩
      have hk1 : compStepBlock c k₁ =
          (compBlockKeys c)[b.val]'(by simpa [compBlockSizes] using b.isLt) := by
        simpa [k₁] using compStepBlock_blockOffset_add c b ⟨1, hlt⟩
      by_cases hkk0 : k = k₀
      · subst hkk0; simp [w, hk0, hk1]
      · by_cases hkk1 : k = k₁
        · subst hkk1; simp [w, hk0, hk1]
        · simp [w, Equiv.swap_apply_of_ne_of_ne hkk0 hkk1]
    have hw1 : w = 1 := (Subgroup.mem_bot.mp (hbot ▸ hw_mem))
    have hcontr := congrArg (fun σ : Equiv.Perm _ ↦ σ k₀) hw1
    simp [w] at hcontr
    exact hne hcontr.symm
  · intro hle
    rw [Subgroup.eq_bot_iff_forall]
    intro w hw
    rw [mem_parabolicYoungSubgroup_iff] at hw
    ext k
    have hksum : k.val < (compBlockSizes c).sum := by rw [sum_compBlockSizes]; exact k.isLt
    have hwksum : (w k).val < (compBlockSizes c).sum := by
      rw [sum_compBlockSizes]; exact (w k).isLt
    obtain ⟨b₁, j₁, hk₁⟩ := exists_block_of_lt_sum (compBlockSizes c) hksum
    obtain ⟨b₂, j₂, hk₂⟩ := exists_block_of_lt_sum (compBlockSizes c) hwksum
    have hsb₁ : compStepBlock c k =
        (compBlockKeys c)[b₁.val]'(by simpa [compBlockSizes] using b₁.isLt) := by
      have hk_eq : k = ⟨blockOffset c b₁ + j₁.val,
          lt_of_lt_of_le (Nat.add_lt_add_left j₁.isLt _) (blockOffset_add_blockSize_le c b₁)⟩ :=
        Fin.ext hk₁
      rw [hk_eq]; exact compStepBlock_blockOffset_add c b₁ j₁
    have hsb₂ : compStepBlock c (w k) =
        (compBlockKeys c)[b₂.val]'(by simpa [compBlockSizes] using b₂.isLt) := by
      have hwk_eq : w k = ⟨blockOffset c b₂ + j₂.val,
          lt_of_lt_of_le (Nat.add_lt_add_left j₂.isLt _) (blockOffset_add_blockSize_le c b₂)⟩ :=
        Fin.ext hk₂
      rw [hwk_eq]; exact compStepBlock_blockOffset_add c b₂ j₂
    have hkey_eq : (compBlockKeys c)[b₂.val]'(by simpa [compBlockSizes] using b₂.isLt) =
        (compBlockKeys c)[b₁.val]'(by simpa [compBlockSizes] using b₁.isLt) := by
      rw [← hsb₂, ← hsb₁, hw k]
    have hb_eq : b₂.val = b₁.val :=
      (List.Nodup.getElem_inj_iff (nodup_compBlockKeys c)).mp hkey_eq
    have hj₁ : j₁.val = 0 := by
      have h1 := hle b₁; rw [blockSize] at h1; have h2 := j₁.isLt; omega
    have hj₂ : j₂.val = 0 := by
      have h1 := hle b₂; rw [blockSize] at h1; have h2 := j₂.isLt; omega
    have hfin : b₂ = b₁ := Fin.ext hb_eq
    subst hfin
    simp only [Equiv.Perm.coe_one, id_eq]
    rw [hk₂, hk₁, hj₁, hj₂]

private lemma parabolicYoungSubgroup_eq_bot_of_isComplete {V : Type*} [Fintype V] [LinearOrder V]
    {d : V → ℕ} {c : QuiverComposition d} (hc : IsCompleteComposition c) :
    parabolicYoungSubgroup c = ⊥ := by
  rw [parabolicYoungSubgroup_eq_bot_iff]
  intro b
  rw [blockSize]
  have hb : b.val < (compBlockKeys c).length := by simpa [compBlockSizes] using b.isLt
  have hget : (compBlockSizes c)[b.val] =
      c.steps[(compBlockKeys c)[b.val].1] (compBlockKeys c)[b.val].2 := by
    simp [compBlockSizes]
  rw [hget]
  let p := (compBlockKeys c)[b.val]
  have h1 : _root_.Quiver.totalDim c.steps[p.1] = 1 :=
    (isCompleteComposition_iff c).mp hc c.steps[p.1] (List.getElem_mem _)
  have hle : c.steps[p.1] p.2 ≤ _root_.Quiver.totalDim c.steps[p.1] := by
    rw [_root_.Quiver.totalDim_apply]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p.2)
  change c.steps[p.1] p.2 ≤ 1
  omega

end BlockDecomposition

/-! ### Parabolic Staircase Polynomials, Thick Idempotents, and Projective Modules -/

section ParabolicThickIdemp

private lemma isLeftRegular_neg_X {Λ : Type*} [CommRing Λ] {n : ℕ} (k : Fin n) :
    IsLeftRegular (-MvPolynomial.X k : MvPolynomial (Fin n) Λ) := by
  intro f g hfg
  ext m
  have h1 : ((-MvPolynomial.X k) * f).coeff (Finsupp.single k 1 + m) =
      ((-MvPolynomial.X k) * g).coeff (Finsupp.single k 1 + m) :=
    congrArg (fun p : MvPolynomial (Fin n) Λ ↦ p.coeff (Finsupp.single k 1 + m)) hfg
  simp only [neg_mul, MvPolynomial.coeff_neg, MvPolynomial.coeff_X_mul] at h1
  exact neg_inj.mp h1

private lemma isLeftRegular_negBlockPolyHom_staircase {Λ : Type*} [CommRing Λ] {n a L : ℕ}
    (haL : a + L ≤ n) :
    IsLeftRegular
      (QuiverHeckeAlgebra.negBlockPolyHom Λ a L haL
        (PaperLib.MvPolynomial.staircaseMonomial Λ L)) := by
  rw [PaperLib.MvPolynomial.staircaseMonomial_def, map_prod]
  refine Finset.prod_induction _ IsLeftRegular (fun _ _ ha hb ↦ ha.mul hb)
    (fun _ _ h ↦ by simpa using h) ?_
  intro j _
  rw [map_pow, QuiverHeckeAlgebra.negBlockPolyHom_X]
  exact (isLeftRegular_neg_X _).pow _

/-- The parabolic staircase polynomial
`Δ_c = ∏_b ∏_{j = 0}^{L_b - 1} (-X_{a_b + j})^{L_b - 1 - j}` attached to
`c : QuiverComposition d`. -/
noncomputable def parabolicStaircasePoly (Λ : Type*) [CommRing Λ] {V : Type*} [Fintype V]
    [LinearOrder V] {d : V → ℕ} (c : QuiverComposition d) :
    MvPolynomial (Fin (_root_.Quiver.totalDim d)) Λ :=
  ∏ b : Fin (compBlockSizes c).length,
    QuiverHeckeAlgebra.negBlockPolyHom Λ (blockOffset c b) (blockSize c b)
      (blockOffset_add_blockSize_le c b)
      (PaperLib.MvPolynomial.staircaseMonomial Λ (blockSize c b))

/-- `parabolicStaircasePoly Λ c` is a left-regular (non-zero-divisor) polynomial over any
commutative ring `Λ`. -/
theorem isLeftRegular_parabolicStaircasePoly (Λ : Type*) [CommRing Λ] {V : Type*} [Fintype V]
    [LinearOrder V] {d : V → ℕ} (c : QuiverComposition d) :
    IsLeftRegular (parabolicStaircasePoly Λ c) := by
  rw [parabolicStaircasePoly]
  refine Finset.prod_induction _ IsLeftRegular (fun _ _ ha hb ↦ ha.mul hb)
    (fun _ _ h ↦ by simpa using h) ?_
  intro b _
  exact isLeftRegular_negBlockPolyHom_staircase (blockOffset_add_blockSize_le c b)

/-- Over any nontrivial ring `Λ`, `parabolicStaircasePoly Λ c` is nonzero. -/
theorem parabolicStaircasePoly_ne_zero (Λ : Type*) [CommRing Λ] [Nontrivial Λ] {V : Type*}
    [Fintype V] [LinearOrder V] {d : V → ℕ} (c : QuiverComposition d) :
    parabolicStaircasePoly Λ c ≠ 0 := by
  intro h0
  have hev := congrArg (MvPolynomial.eval (fun _ : Fin (_root_.Quiver.totalDim d) ↦ (-1 : Λ))) h0
  rw [map_zero, parabolicStaircasePoly, map_prod] at hev
  have h1 : (∏ b : Fin (compBlockSizes c).length,
      MvPolynomial.eval (fun _ ↦ (-1 : Λ))
        (QuiverHeckeAlgebra.negBlockPolyHom Λ (blockOffset c b) (blockSize c b)
          (blockOffset_add_blockSize_le c b)
          (PaperLib.MvPolynomial.staircaseMonomial Λ (blockSize c b)))) = 1 := by
    refine Finset.prod_eq_one fun b _ ↦ ?_
    rw [PaperLib.MvPolynomial.staircaseMonomial_def, map_prod, map_prod]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [map_pow, QuiverHeckeAlgebra.negBlockPolyHom_X, map_pow, map_neg, MvPolynomial.eval_X,
      neg_neg, one_pow]
  rw [h1] at hev
  exact one_ne_zero hev

private noncomputable def blockCornerIdemp (Λ : Type*) [CommRing Λ] {V : Type*} [Fintype V]
    [LinearOrder V] (Q : Matrix V V (MvPolynomial (Fin 2) Λ))
    [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] {d : V → ℕ}
    (c : QuiverComposition d) (b : Fin (compBlockSizes c).length) :
    QuiverHeckeAlgebra.WeightCorner Λ Q (compWord c) :=
  QuiverHeckeAlgebra.blockNilHeckeHom (Q := Q) (blockOffset_add_blockSize_le c b)
    (compWord_blockOffset_add c b) (NilHeckeAlgebra.thickIdemp Λ (blockSize c b))

private lemma isIdempotentElem_blockCornerIdemp (Λ : Type*) [CommRing Λ] {V : Type*} [Fintype V]
    [LinearOrder V] (Q : Matrix V V (MvPolynomial (Fin 2) Λ))
    [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] {d : V → ℕ}
    (c : QuiverComposition d) (b : Fin (compBlockSizes c).length) :
    IsIdempotentElem (blockCornerIdemp Λ Q c b) := by
  change blockCornerIdemp Λ Q c b * blockCornerIdemp Λ Q c b = blockCornerIdemp Λ Q c b
  rw [blockCornerIdemp, ← map_mul, NilHeckeAlgebra.isIdempotentElem_thickIdemp]

private lemma commute_blockCornerIdemp (Λ : Type*) [CommRing Λ] {V : Type*} [Fintype V]
    [LinearOrder V] (Q : Matrix V V (MvPolynomial (Fin 2) Λ))
    [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] {d : V → ℕ}
    (c : QuiverComposition d) (b₁ b₂ : Fin (compBlockSizes c).length) :
    Commute (blockCornerIdemp Λ Q c b₁) (blockCornerIdemp Λ Q c b₂) := by
  rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
  · exact QuiverHeckeAlgebra.commute_blockNilHeckeHom _ _
      (Or.inl (blockOffset_add_blockSize_le_of_lt c hlt)) _ _ _ _
  · exact Commute.refl _
  · exact QuiverHeckeAlgebra.commute_blockNilHeckeHom _ _
      (Or.inr (blockOffset_add_blockSize_le_of_lt c hgt)) _ _ _ _

private noncomputable def parabolicCornerIdemp (Λ : Type*) [CommRing Λ] {V : Type*} [Fintype V]
    [LinearOrder V] (Q : Matrix V V (MvPolynomial (Fin 2) Λ))
    [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] {d : V → ℕ}
    (c : QuiverComposition d) : QuiverHeckeAlgebra.WeightCorner Λ Q (compWord c) :=
  ((List.finRange (compBlockSizes c).length).map (blockCornerIdemp Λ Q c)).prod

/-- The parabolic thick KLR idempotent `e_c ∈ e(compWord c) H_n(Λ, Q) e(compWord c)` formed as
the commuting product of block nil-Hecke thick idempotents along `c : QuiverComposition d`. -/
noncomputable def parabolicIdemp (Λ : Type*) [CommRing Λ] {V : Type*} [Fintype V]
    [LinearOrder V] (Q : Matrix V V (MvPolynomial (Fin 2) Λ))
    [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] {d : V → ℕ}
    (c : QuiverComposition d) :
    QuiverHeckeAlgebra Λ Q (_root_.Quiver.totalDim d) :=
  (parabolicCornerIdemp Λ Q c).val

/-- Left absorption `e(compWord c) * parabolicIdemp Λ Q c = parabolicIdemp Λ Q c`. -/
@[simp, grind =]
theorem e_compWord_mul_parabolicIdemp (Λ : Type*) [CommRing Λ] {V : Type*} [Fintype V]
    [LinearOrder V] (Q : Matrix V V (MvPolynomial (Fin 2) Λ))
    [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] {d : V → ℕ}
    (c : QuiverComposition d) :
    QuiverHeckeAlgebra.e Λ Q (compWord c) * parabolicIdemp Λ Q c = parabolicIdemp Λ Q c :=
  (parabolicCornerIdemp Λ Q c).e_mul

/-- Right absorption `parabolicIdemp Λ Q c * e(compWord c) = parabolicIdemp Λ Q c`. -/
@[simp, grind =]
theorem parabolicIdemp_mul_e_compWord (Λ : Type*) [CommRing Λ] {V : Type*} [Fintype V]
    [LinearOrder V] (Q : Matrix V V (MvPolynomial (Fin 2) Λ))
    [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] {d : V → ℕ}
    (c : QuiverComposition d) :
    parabolicIdemp Λ Q c * QuiverHeckeAlgebra.e Λ Q (compWord c) = parabolicIdemp Λ Q c :=
  (parabolicCornerIdemp Λ Q c).mul_e

private lemma isIdempotentElem_list_prod_comm {M : Type*} [Monoid M] (l : List M)
    (hid : ∀ a ∈ l, IsIdempotentElem a) (hcomm : ∀ a ∈ l, ∀ b ∈ l, Commute a b) :
    IsIdempotentElem l.prod := by
  induction l with
  | nil => exact IsIdempotentElem.one
  | cons a t ih =>
    rw [List.prod_cons]
    have ha : IsIdempotentElem a := hid a List.mem_cons_self
    have ht : IsIdempotentElem t.prod :=
      ih (fun x hx ↦ hid x (List.mem_cons_of_mem a hx))
        (fun x hx y hy ↦ hcomm x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))
    have hcat : Commute a t.prod :=
      Commute.list_prod_right t a fun b hb ↦
        hcomm a List.mem_cons_self b (List.mem_cons_of_mem a hb)
    exact ha.mul_of_commute hcat ht

/-- `parabolicIdemp Λ Q c` is an idempotent in `QuiverHeckeAlgebra Λ Q (totalDim d)`. -/
theorem isIdempotentElem_parabolicIdemp (Λ : Type*) [CommRing Λ] {V : Type*} [Fintype V]
    [LinearOrder V] (Q : Matrix V V (MvPolynomial (Fin 2) Λ))
    [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] {d : V → ℕ}
    (c : QuiverComposition d) :
    IsIdempotentElem (parabolicIdemp Λ Q c) := by
  have h := isIdempotentElem_list_prod_comm
    ((List.finRange (compBlockSizes c).length).map (blockCornerIdemp Λ Q c))
    (fun a ha ↦ by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      exact isIdempotentElem_blockCornerIdemp Λ Q c b)
    (fun a ha x hx ↦ by
      obtain ⟨b₁, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨b₂, _, rfl⟩ := List.mem_map.mp hx
      exact commute_blockCornerIdemp Λ Q c b₁ b₂)
  exact congrArg QuiverHeckeAlgebra.WeightCorner.val h

/-- When `parabolicYoungSubgroup c = ⊥`, `parabolicIdemp Λ Q c` reduces to the weight idempotent
`e Λ Q (compWord c)`. -/
theorem parabolicIdemp_eq_e_of_parabolicYoungSubgroup_eq_bot (Λ : Type*) [CommRing Λ]
    {V : Type*} [Fintype V] [LinearOrder V] (Q : Matrix V V (MvPolynomial (Fin 2) Λ))
    [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] {d : V → ℕ}
    {c : QuiverComposition d} (hbot : parabolicYoungSubgroup c = ⊥) :
    parabolicIdemp Λ Q c = QuiverHeckeAlgebra.e Λ Q (compWord c) := by
  have hle := (parabolicYoungSubgroup_eq_bot_iff c).mp hbot
  have h1 : parabolicCornerIdemp Λ Q c = 1 := by
    rw [parabolicCornerIdemp]
    refine List.prod_eq_one fun x hx ↦ ?_
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    rw [blockCornerIdemp]
    have hsz := hle b
    have hthick : NilHeckeAlgebra.thickIdemp Λ (blockSize c b) = 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hsz with h0 | h1
      · rw [h0]; exact NilHeckeAlgebra.thickIdemp_zero Λ
      · rw [h1]; exact NilHeckeAlgebra.thickIdemp_one Λ
    rw [hthick, map_one]
  exact congrArg QuiverHeckeAlgebra.WeightCorner.val h1

private lemma polyRep_blockCornerIdemp_staircase (Λ : Type*) [CommRing Λ] {V : Type*} [Fintype V]
    [LinearOrder V] (Q : Matrix V V (MvPolynomial (Fin 2) Λ))
    [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] {d : V → ℕ}
    (c : QuiverComposition d) (b : Fin (compBlockSizes c).length) :
    QuiverHeckeAlgebra.polyRep Λ Q (_root_.Quiver.totalDim d) (blockCornerIdemp Λ Q c b).val
        (Pi.single (compWord c) (parabolicStaircasePoly Λ c)) =
      Pi.single (compWord c) (parabolicStaircasePoly Λ c) := by
  let rest : MvPolynomial (Fin (_root_.Quiver.totalDim d)) Λ :=
    ∏ b' ∈ Finset.univ.erase b,
      QuiverHeckeAlgebra.negBlockPolyHom Λ (blockOffset c b') (blockSize c b')
        (blockOffset_add_blockSize_le c b')
        (PaperLib.MvPolynomial.staircaseMonomial Λ (blockSize c b'))
  have hsplit : parabolicStaircasePoly Λ c =
      rest * QuiverHeckeAlgebra.negBlockPolyHom Λ (blockOffset c b) (blockSize c b)
        (blockOffset_add_blockSize_le c b)
        (PaperLib.MvPolynomial.staircaseMonomial Λ (blockSize c b)) := by
    rw [parabolicStaircasePoly, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b),
      mul_comm]
  have hrest_inv : ∀ r : Fin (blockSize c b - 1),
      MvPolynomial.rename
        (TauCeti.BraidGroup.transposition (⟨blockOffset c b + r.val, by
          have := blockOffset_add_blockSize_le c b; have := r.isLt; omega⟩ :
          Fin (_root_.Quiver.totalDim d - 1))) rest = rest := by
    intro r
    rw [map_prod]
    refine Finset.prod_congr rfl fun b' hb' ↦ ?_
    have hne : b' ≠ b := Finset.ne_of_mem_erase hb'
    have hdisj : blockOffset c b + blockSize c b ≤ blockOffset c b' ∨
        blockOffset c b' + blockSize c b' ≤ blockOffset c b := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr (blockOffset_add_blockSize_le_of_lt c hlt)
      · exact Or.inl (blockOffset_add_blockSize_le_of_lt c hgt)
    exact QuiverHeckeAlgebra.rename_transposition_negBlockPolyHom_of_disjoint
      (blockOffset_add_blockSize_le c b) (blockOffset_add_blockSize_le c b') hdisj r _
  rw [hsplit, blockCornerIdemp,
    QuiverHeckeAlgebra.polyRep_blockNilHeckeHom_single (blockOffset_add_blockSize_le c b)
      (compWord_blockOffset_add c b) hrest_inv,
    NilHeckeAlgebra.polyRep_thickIdemp_staircase]

/-- In Rouquier's polynomial representation, `parabolicIdemp Λ Q c` fixes
`Pi.single (compWord c) (parabolicStaircasePoly Λ c)`. -/
theorem polyRep_parabolicIdemp_staircase (Λ : Type*) [CommRing Λ] {V : Type*} [Fintype V]
    [LinearOrder V] (Q : Matrix V V (MvPolynomial (Fin 2) Λ))
    [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] {d : V → ℕ}
    (c : QuiverComposition d) :
    QuiverHeckeAlgebra.polyRep Λ Q (_root_.Quiver.totalDim d) (parabolicIdemp Λ Q c)
        (Pi.single (compWord c) (parabolicStaircasePoly Λ c)) =
      Pi.single (compWord c) (parabolicStaircasePoly Λ c) := by
  have haux : ∀ l : List (Fin (compBlockSizes c).length),
      QuiverHeckeAlgebra.polyRep Λ Q (_root_.Quiver.totalDim d)
          (l.map (blockCornerIdemp Λ Q c)).prod.val
          (Pi.single (compWord c) (parabolicStaircasePoly Λ c)) =
        Pi.single (compWord c) (parabolicStaircasePoly Λ c) := by
    intro l
    induction l with
    | nil =>
      simp [QuiverHeckeAlgebra.WeightCorner.val_one, QuiverHeckeAlgebra.polyRep_e]
    | cons b t ih =>
      rw [List.map_cons, List.prod_cons, QuiverHeckeAlgebra.WeightCorner.val_mul, map_mul,
        mul_apply_eq_comp, ih, polyRep_blockCornerIdemp_staircase]
  exact haux (List.finRange (compBlockSizes c).length)

/-- Over any nontrivial coefficient ring `Λ`, the thick idempotent `parabolicIdemp Λ Q c` is
nonzero in `QuiverHeckeAlgebra Λ Q (totalDim d)`. -/
theorem parabolicIdemp_ne_zero (Λ : Type*) [CommRing Λ] [Nontrivial Λ] {V : Type*} [Fintype V]
    [LinearOrder V] (Q : Matrix V V (MvPolynomial (Fin 2) Λ))
    [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] {d : V → ℕ}
    (c : QuiverComposition d) :
    parabolicIdemp Λ Q c ≠ 0 := by
  intro h0
  have h := polyRep_parabolicIdemp_staircase Λ Q c
  rw [h0, map_zero, LinearMap.zero_apply] at h
  have hc := congrFun h (compWord c)
  simp only [Pi.zero_apply, Pi.single_eq_same] at hc
  exact parabolicStaircasePoly_ne_zero Λ c hc.symm

/-- Whenever `parabolicYoungSubgroup c ≠ ⊥`, `parabolicIdemp Λ Q c` annihilates
`Pi.single (compWord c) 1` in Rouquier's polynomial representation. -/
theorem polyRep_parabolicIdemp_single_one_of_ne_bot (Λ : Type*) [CommRing Λ] {V : Type*}
    [Fintype V] [LinearOrder V] (Q : Matrix V V (MvPolynomial (Fin 2) Λ))
    [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] {d : V → ℕ}
    {c : QuiverComposition d} (hne : parabolicYoungSubgroup c ≠ ⊥) :
    QuiverHeckeAlgebra.polyRep Λ Q (_root_.Quiver.totalDim d) (parabolicIdemp Λ Q c)
        (Pi.single (compWord c) 1) = 0 := by
  have hnotle : ¬ ∀ b : Fin (compBlockSizes c).length, blockSize c b ≤ 1 := by
    intro hall; exact hne ((parabolicYoungSubgroup_eq_bot_iff c).mpr hall)
  push Not at hnotle
  obtain ⟨b₀, hb₀⟩ := hnotle
  have hfactor : ∃ r : QuiverHeckeAlgebra.WeightCorner Λ Q (compWord c),
      parabolicCornerIdemp Λ Q c = r * blockCornerIdemp Λ Q c b₀ := by
    have haux : ∀ l : List (Fin (compBlockSizes c).length), b₀ ∈ l →
        ∃ r : QuiverHeckeAlgebra.WeightCorner Λ Q (compWord c),
          (l.map (blockCornerIdemp Λ Q c)).prod = r * blockCornerIdemp Λ Q c b₀ := by
      intro l hl
      induction l with
      | nil => simp at hl
      | cons b t ih =>
        rw [List.map_cons, List.prod_cons]
        rcases List.mem_cons.mp hl with rfl | hbt
        · refine ⟨(t.map (blockCornerIdemp Λ Q c)).prod, ?_⟩
          exact Commute.list_prod_right _ _ fun x hx ↦ by
            obtain ⟨b', _, rfl⟩ := List.mem_map.mp hx
            exact commute_blockCornerIdemp Λ Q c b₀ b'
        · obtain ⟨r, hr⟩ := ih hbt
          exact ⟨blockCornerIdemp Λ Q c b * r, by rw [hr, mul_assoc]⟩
    exact haux (List.finRange (compBlockSizes c).length) (List.mem_finRange b₀)
  obtain ⟨r, hr⟩ := hfactor
  have hval : parabolicIdemp Λ Q c = r.val * (blockCornerIdemp Λ Q c b₀).val :=
    congrArg QuiverHeckeAlgebra.WeightCorner.val hr
  rw [hval, map_mul, mul_apply_eq_comp]
  have h1 : (Pi.single (compWord c) (1 : MvPolynomial (Fin (_root_.Quiver.totalDim d)) Λ) :
      QuiverPolyModule Λ Q (_root_.Quiver.totalDim d)) =
      Pi.single (compWord c)
        ((1 : MvPolynomial (Fin (_root_.Quiver.totalDim d)) Λ) *
          QuiverHeckeAlgebra.negBlockPolyHom Λ (blockOffset c b₀) (blockSize c b₀)
            (blockOffset_add_blockSize_le c b₀) 1) := by
    simp
  rw [h1, blockCornerIdemp,
    QuiverHeckeAlgebra.polyRep_blockNilHeckeHom_single (blockOffset_add_blockSize_le c b₀)
      (compWord_blockOffset_add c b₀) (fun _ ↦ map_one _),
    NilHeckeAlgebra.polyRep_thickIdemp_one_of_two_le Λ hb₀, map_zero, mul_zero,
    Pi.single_zero, map_zero]

private lemma block_transposition_mem_parabolicYoungSubgroup {V : Type*} [Fintype V]
    [LinearOrder V] {d : V → ℕ} (c : QuiverComposition d) (b : Fin (compBlockSizes c).length)
    (r : Fin (blockSize c b - 1)) :
    TauCeti.BraidGroup.transposition (⟨blockOffset c b + r.val, by
      have := blockOffset_add_blockSize_le c b; have := r.isLt; omega⟩ :
      Fin (_root_.Quiver.totalDim d - 1)) ∈ parabolicYoungSubgroup c := by
  let r' : Fin (_root_.Quiver.totalDim d - 1) := ⟨blockOffset c b + r.val, by
    have := blockOffset_add_blockSize_le c b; have := r.isLt; omega⟩
  rw [mem_parabolicYoungSubgroup_iff]
  intro k
  have hk0 : compStepBlock c (TauCeti.BraidGroup.strand r') =
      (compBlockKeys c)[b.val]'(by simpa [compBlockSizes] using b.isLt) := by
    have hs : TauCeti.BraidGroup.strand r' = ⟨blockOffset c b + r.val, by
        have := blockOffset_add_blockSize_le c b; have := r.isLt; omega⟩ := by
      ext; simp [r', TauCeti.BraidGroup.val_strand]
    rw [hs]; exact compStepBlock_blockOffset_add c b ⟨r.val, by omega⟩
  have hk1 : compStepBlock c (TauCeti.BraidGroup.strandSucc r') =
      (compBlockKeys c)[b.val]'(by simpa [compBlockSizes] using b.isLt) := by
    have hs : TauCeti.BraidGroup.strandSucc r' = ⟨blockOffset c b + (r.val + 1), by
        have := blockOffset_add_blockSize_le c b; have := r.isLt; omega⟩ := by
      ext; simp [r', TauCeti.BraidGroup.val_strandSucc]; omega
    rw [hs]; exact compStepBlock_blockOffset_add c b ⟨r.val + 1, by omega⟩
  change compStepBlock c (TauCeti.BraidGroup.transposition r' k) = compStepBlock c k
  rw [TauCeti.BraidGroup.transposition_eq_swap]
  by_cases h1 : k = TauCeti.BraidGroup.strand r'
  · subst h1; rw [Equiv.swap_apply_left, hk1, hk0]
  · by_cases h2 : k = TauCeti.BraidGroup.strandSucc r'
    · subst h2; rw [Equiv.swap_apply_right, hk0, hk1]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Every `W_c`-invariant polynomial `f ∈ parabolicInvariantSubmodule Λ c` commutes with the thick
idempotent `parabolicIdemp Λ Q c` in `QuiverHeckeAlgebra Λ Q (totalDim d)`. -/
theorem commute_parabolicIdemp_dotAlgHom (Λ : Type*) [CommRing Λ] {V : Type*} [Fintype V]
    [LinearOrder V] (Q : Matrix V V (MvPolynomial (Fin 2) Λ))
    [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] {d : V → ℕ}
    {c : QuiverComposition d} {f : MvPolynomial (Fin (_root_.Quiver.totalDim d)) Λ}
    (hf : f ∈ parabolicInvariantSubmodule Λ c) :
    Commute (parabolicIdemp Λ Q c)
      (QuiverHeckeAlgebra.dotAlgHom Λ Q (_root_.Quiver.totalDim d) f) := by
  let fC : QuiverHeckeAlgebra.WeightCorner Λ Q (compWord c) :=
    ⟨QuiverHeckeAlgebra.dotAlgHom Λ Q (_root_.Quiver.totalDim d) f *
        QuiverHeckeAlgebra.e Λ Q (compWord c),
      by rw [← mul_assoc, ← QuiverHeckeAlgebra.commute_dotAlgHom_e, mul_assoc,
        QuiverHeckeAlgebra.e_mul_self],
      by rw [mul_assoc, QuiverHeckeAlgebra.e_mul_self]⟩
  have hcomm_block : ∀ b : Fin (compBlockSizes c).length,
      Commute (blockCornerIdemp Λ Q c b) fC := by
    intro b
    apply QuiverHeckeAlgebra.WeightCorner.ext
    rw [QuiverHeckeAlgebra.WeightCorner.val_mul, QuiverHeckeAlgebra.WeightCorner.val_mul,
      blockCornerIdemp]
    exact (QuiverHeckeAlgebra.commute_blockNilHeckeHom_dotAlgHom
      (blockOffset_add_blockSize_le c b) (compWord_blockOffset_add c b)
      (fun r ↦ hf _ (block_transposition_mem_parabolicYoungSubgroup c b r)) _).eq
  have hcommC : Commute (parabolicCornerIdemp Λ Q c) fC := by
    rw [parabolicCornerIdemp]
    refine Commute.list_prod_left _ fC fun x hx ↦ ?_
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    exact hcomm_block b
  have hval := congrArg QuiverHeckeAlgebra.WeightCorner.val hcommC
  change parabolicIdemp Λ Q c *
      (QuiverHeckeAlgebra.dotAlgHom Λ Q (_root_.Quiver.totalDim d) f *
        QuiverHeckeAlgebra.e Λ Q (compWord c)) =
    (QuiverHeckeAlgebra.dotAlgHom Λ Q (_root_.Quiver.totalDim d) f *
      QuiverHeckeAlgebra.e Λ Q (compWord c)) * parabolicIdemp Λ Q c at hval
  rw [← mul_assoc, mul_assoc (QuiverHeckeAlgebra.dotAlgHom Λ Q _ f)
    (QuiverHeckeAlgebra.e Λ Q _) (parabolicIdemp Λ Q c), e_compWord_mul_parabolicIdemp] at hval
  have he_abs : parabolicIdemp Λ Q c *
      (QuiverHeckeAlgebra.dotAlgHom Λ Q (_root_.Quiver.totalDim d) f *
      QuiverHeckeAlgebra.e Λ Q (compWord c)) =
      parabolicIdemp Λ Q c * QuiverHeckeAlgebra.dotAlgHom Λ Q (_root_.Quiver.totalDim d) f := by
    rw [(QuiverHeckeAlgebra.commute_dotAlgHom_e Λ Q f (compWord c)).eq,
      ← mul_assoc, parabolicIdemp_mul_e_compWord]
  rw [← mul_assoc] at he_abs
  rw [he_abs] at hval
  exact hval

/-- Parabolic projective left `QuiverHeckeAlgebra Λ Q (totalDim d)`-module
`P(c) = H_n(Λ, Q) · e_c` generated by the parabolic thick idempotent `parabolicIdemp Λ Q c`. -/
@[expose]
noncomputable def parabolicProjectiveModule (Λ : Type*) [CommRing Λ] {V : Type*} [Fintype V]
    [LinearOrder V] (Q : Matrix V V (MvPolynomial (Fin 2) Λ))
    [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] {d : V → ℕ}
    (c : QuiverComposition d) :
    Submodule (QuiverHeckeAlgebra Λ Q (_root_.Quiver.totalDim d))
      (QuiverHeckeAlgebra Λ Q (_root_.Quiver.totalDim d)) :=
  Submodule.span (QuiverHeckeAlgebra Λ Q (_root_.Quiver.totalDim d)) {parabolicIdemp Λ Q c}

/-- Definitional unfolding of `PaperLib.RepresentationTheory.parabolicProjectiveModule`. -/
theorem parabolicProjectiveModule_def (Λ : Type*) [CommRing Λ] {V : Type*} [Fintype V]
    [LinearOrder V] (Q : Matrix V V (MvPolynomial (Fin 2) Λ))
    [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] {d : V → ℕ}
    (c : QuiverComposition d) :
    parabolicProjectiveModule Λ Q c =
      Submodule.span (QuiverHeckeAlgebra Λ Q (_root_.Quiver.totalDim d))
        {parabolicIdemp Λ Q c} := rfl

/-- The generating thick idempotent `parabolicIdemp Λ Q c` lies in
`parabolicProjectiveModule Λ Q c`. -/
theorem parabolicIdemp_mem_parabolicProjectiveModule (Λ : Type*) [CommRing Λ] {V : Type*}
    [Fintype V] [LinearOrder V] (Q : Matrix V V (MvPolynomial (Fin 2) Λ))
    [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] {d : V → ℕ}
    (c : QuiverComposition d) :
    parabolicIdemp Λ Q c ∈ parabolicProjectiveModule Λ Q c :=
  Submodule.subset_span (Set.mem_singleton _)

/-- Membership characterization for `parabolicProjectiveModule Λ Q c`:
`x ∈ H_n · e_c ↔ x * e_c = x`. -/
@[grind =]
theorem mem_parabolicProjectiveModule_iff (Λ : Type*) [CommRing Λ] {V : Type*} [Fintype V]
    [LinearOrder V] (Q : Matrix V V (MvPolynomial (Fin 2) Λ))
    [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] {d : V → ℕ}
    {c : QuiverComposition d} {x : QuiverHeckeAlgebra Λ Q (_root_.Quiver.totalDim d)} :
    x ∈ parabolicProjectiveModule Λ Q c ↔ x * parabolicIdemp Λ Q c = x := by
  rw [parabolicProjectiveModule_def, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    change (a * parabolicIdemp Λ Q c) * parabolicIdemp Λ Q c = a * parabolicIdemp Λ Q c
    rw [mul_assoc, isIdempotentElem_parabolicIdemp Λ Q c]
  · intro hx
    exact ⟨x, hx⟩

/-- Every parabolic projective module `H_n · e_c` is contained in the weight projective module
`H_n · e(compWord c)`. -/
theorem parabolicProjectiveModule_le_e (Λ : Type*) [CommRing Λ] {V : Type*} [Fintype V]
    [LinearOrder V] (Q : Matrix V V (MvPolynomial (Fin 2) Λ))
    [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] {d : V → ℕ}
    (c : QuiverComposition d) :
    parabolicProjectiveModule Λ Q c ≤
      Submodule.span (QuiverHeckeAlgebra Λ Q (_root_.Quiver.totalDim d))
        {QuiverHeckeAlgebra.e Λ Q (compWord c)} := by
  rw [parabolicProjectiveModule_def, Submodule.span_singleton_le_iff_mem,
    Submodule.mem_span_singleton]
  exact ⟨parabolicIdemp Λ Q c, parabolicIdemp_mul_e_compWord Λ Q c⟩

/-- For any complete composition `c`, `parabolicProjectiveModule Λ Q c` equals the weight
projective module `H_n · e(compWord c)`. -/
theorem parabolicProjectiveModule_eq_e_of_isComplete (Λ : Type*) [CommRing Λ] {V : Type*}
    [Fintype V] [LinearOrder V] (Q : Matrix V V (MvPolynomial (Fin 2) Λ))
    [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] {d : V → ℕ}
    {c : QuiverComposition d} (hc : IsCompleteComposition c) :
    parabolicProjectiveModule Λ Q c =
      Submodule.span (QuiverHeckeAlgebra Λ Q (_root_.Quiver.totalDim d))
        {QuiverHeckeAlgebra.e Λ Q (compWord c)} := by
  rw [parabolicProjectiveModule_def,
    parabolicIdemp_eq_e_of_parabolicYoungSubgroup_eq_bot Λ Q
      (parabolicYoungSubgroup_eq_bot_of_isComplete hc)]

/-- Non-collapse characterization: over any nontrivial ring `Λ`, the weight idempotent
`e(compWord c)` lies in `parabolicProjectiveModule Λ Q c` if and only if
`parabolicYoungSubgroup c = ⊥`. -/
theorem e_compWord_mem_parabolicProjectiveModule_iff (Λ : Type*) [CommRing Λ] [Nontrivial Λ]
    {V : Type*} [Fintype V] [LinearOrder V] (Q : Matrix V V (MvPolynomial (Fin 2) Λ))
    [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] {d : V → ℕ}
    (c : QuiverComposition d) :
    QuiverHeckeAlgebra.e Λ Q (compWord c) ∈ parabolicProjectiveModule Λ Q c ↔
      parabolicYoungSubgroup c = ⊥ := by
  constructor
  · intro hmem
    by_contra hne
    rw [mem_parabolicProjectiveModule_iff, e_compWord_mul_parabolicIdemp] at hmem
    have h0 := polyRep_parabolicIdemp_single_one_of_ne_bot Λ Q hne
    rw [hmem, QuiverHeckeAlgebra.polyRep_e, QuiverHeckeAlgebra.polyEndE_apply_eq_single,
      Pi.single_eq_same] at h0
    have h1 := congrFun h0 (compWord c)
    simp only [Pi.single_eq_same, Pi.zero_apply] at h1
    exact one_ne_zero h1
  · intro hbot
    rw [parabolicProjectiveModule_def,
      parabolicIdemp_eq_e_of_parabolicYoungSubgroup_eq_bot Λ Q hbot]
    exact Submodule.subset_span (Set.mem_singleton _)

/-- Whenever `parabolicYoungSubgroup c ≠ ⊥` and `Λ` is nontrivial, `parabolicProjectiveModule Λ Q c`
is a strict submodule of `H_n · e(compWord c)`. -/
theorem parabolicProjectiveModule_lt_e_of_ne_bot (Λ : Type*) [CommRing Λ] [Nontrivial Λ]
    {V : Type*} [Fintype V] [LinearOrder V] (Q : Matrix V V (MvPolynomial (Fin 2) Λ))
    [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] {d : V → ℕ}
    {c : QuiverComposition d} (hne : parabolicYoungSubgroup c ≠ ⊥) :
    parabolicProjectiveModule Λ Q c <
      Submodule.span (QuiverHeckeAlgebra Λ Q (_root_.Quiver.totalDim d))
        {QuiverHeckeAlgebra.e Λ Q (compWord c)} := by
  refine lt_of_le_of_ne (parabolicProjectiveModule_le_e Λ Q c) ?_
  intro heq
  have hmem : QuiverHeckeAlgebra.e Λ Q (compWord c) ∈ parabolicProjectiveModule Λ Q c := by
    rw [heq]; exact Submodule.subset_span (Set.mem_singleton _)
  exact hne ((e_compWord_mem_parabolicProjectiveModule_iff Λ Q c).mp hmem)

end ParabolicThickIdemp

/-! ### Integral Quiver Schur Algebra, Orthogonal Idempotents, and Invariant Embedding -/

/-- Direct product `∏_{c ∈ Comp(d)} H_n(Λ, Q) · e_c` of the parabolic projective KLR modules
attached to a dimension vector `d`. -/
abbrev ParabolicKLRModule (Λ : Type*) [CommRing Λ] {V : Type*} [Fintype V]
    [LinearOrder V] (Q : Matrix V V (MvPolynomial (Fin 2) Λ))
    [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] (d : V → ℕ) : Type _ :=
  ∀ c : QuiverComposition d, parabolicProjectiveModule Λ Q c

/-- The integral **quiver Schur algebra** `S_Λ(Q, d)` over `Λ`, defined as the endomorphism
algebra `End_{H_n(Λ, Q)}(∏_{c ∈ Comp(d)} H_n(Λ, Q) · e_c)` of `QuiverHeckeAlgebra`-linear
endomorphisms of the parabolic projective KLR module family `ParabolicKLRModule Λ Q d`. -/
abbrev QuiverSchurAlgebra (Λ : Type*) [CommRing Λ] {V : Type*} [Fintype V]
    [LinearOrder V] (Q : Matrix V V (MvPolynomial (Fin 2) Λ))
    [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] (d : V → ℕ) : Type _ :=
  Module.End (QuiverHeckeAlgebra Λ Q (_root_.Quiver.totalDim d)) (ParabolicKLRModule Λ Q d)

namespace QuiverSchurAlgebra

variable {Λ : Type*} [CommRing Λ] {V : Type*} [Fintype V] [LinearOrder V]
  {Q : Matrix V V (MvPolynomial (Fin 2) Λ)}
  [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] {d : V → ℕ}

noncomputable instance instAlgebra : Algebra Λ (QuiverSchurAlgebra Λ Q d) :=
  Module.End.instAlgebra Λ (QuiverHeckeAlgebra Λ Q (_root_.Quiver.totalDim d))
    (ParabolicKLRModule Λ Q d)

/-- Composition idempotent `π_c ∈ QuiverSchurAlgebra Λ Q d` projecting onto the summand
`parabolicProjectiveModule Λ Q c`. -/
noncomputable def schurIdemp (c : QuiverComposition d) : QuiverSchurAlgebra Λ Q d where
  toFun v c' := by classical exact if h : c' = c then h ▸ v c else 0
  map_add' u v := funext fun c' ↦ by
    classical
    by_cases h : c' = c
    · subst h; simp
    · simp [h]
  map_smul' a v := funext fun c' ↦ by
    classical
    by_cases h : c' = c
    · subst h; simp
    · simp [h]

/-- Evaluation of `schurIdemp c` at its own component `c`. -/
@[simp, grind =]
theorem schurIdemp_apply_self (c : QuiverComposition d) (v : ParabolicKLRModule Λ Q d) :
    schurIdemp (Λ := Λ) (Q := Q) c v c = v c := by
  classical
  change (if h : c = c then h ▸ v c else 0) = v c
  simp

/-- Evaluation of `schurIdemp c` at a distinct component `c' ≠ c`. -/
@[simp, grind =]
theorem schurIdemp_apply_of_ne {c c' : QuiverComposition d} (h : c' ≠ c)
    (v : ParabolicKLRModule Λ Q d) :
    schurIdemp (Λ := Λ) (Q := Q) c v c' = 0 := by
  classical
  change (if h' : c' = c then h' ▸ v c else 0) = 0
  simp [h]

/-- Coordinate evaluation of `schurIdemp c` with respect to an explicit `[DecidableEq]`. -/
theorem schurIdemp_apply [DecidableEq (QuiverComposition d)] (c : QuiverComposition d)
    (v : ParabolicKLRModule Λ Q d) (c' : QuiverComposition d) :
    schurIdemp (Λ := Λ) (Q := Q) c v c' = if h : c' = c then h ▸ v c else 0 := by
  by_cases h : c' = c
  · subst h; simp
  · simp [h]

/-- Idempotency `π_c * π_c = π_c` in `QuiverSchurAlgebra Λ Q d`. -/
@[simp, grind =]
theorem schurIdemp_mul_self (c : QuiverComposition d) :
    schurIdemp (Λ := Λ) (Q := Q) c * schurIdemp (Λ := Λ) (Q := Q) c =
      schurIdemp (Λ := Λ) (Q := Q) c := by
  ext v c'
  rw [mul_apply_eq_comp]
  by_cases h : c' = c
  · subst h; simp
  · simp [h]

/-- Orthogonality `π_c₁ * π_c₂ = 0` for distinct compositions `c₁ ≠ c₂`. -/
@[simp, grind =]
theorem schurIdemp_mul_of_ne {c₁ c₂ : QuiverComposition d} (h : c₁ ≠ c₂) :
    schurIdemp (Λ := Λ) (Q := Q) c₁ * schurIdemp (Λ := Λ) (Q := Q) c₂ = 0 := by
  ext v c'
  rw [mul_apply_eq_comp]
  by_cases hc : c' = c₁
  · subst hc; simp [h]
  · simp [hc]

/-- Combined orthogonality and idempotency `π_c₁ * π_c₂ = δ_{c₁, c₂} π_c₁`. -/
theorem schurIdemp_mul_schurIdemp [DecidableEq (QuiverComposition d)]
    (c₁ c₂ : QuiverComposition d) :
    schurIdemp (Λ := Λ) (Q := Q) c₁ * schurIdemp (Λ := Λ) (Q := Q) c₂ =
      if c₁ = c₂ then schurIdemp (Λ := Λ) (Q := Q) c₁ else 0 := by
  by_cases h : c₁ = c₂
  · subst h; simp
  · simp [h]

/-- Each composition idempotent `schurIdemp c` is idempotent. -/
theorem isIdempotentElem_schurIdemp (c : QuiverComposition d) :
    IsIdempotentElem (schurIdemp (Λ := Λ) (Q := Q) c) :=
  schurIdemp_mul_self c

/-- Over any nontrivial coefficient ring `Λ`, every composition idempotent `schurIdemp c` is
nonzero in `QuiverSchurAlgebra Λ Q d`. -/
theorem schurIdemp_ne_zero [Nontrivial Λ] (c : QuiverComposition d) :
    schurIdemp (Λ := Λ) (Q := Q) c ≠ 0 := by
  classical
  intro h0
  let v₀ : ParabolicKLRModule Λ Q d := fun c' ↦
    if _h : c' = c then
      ⟨parabolicIdemp Λ Q c', parabolicIdemp_mem_parabolicProjectiveModule Λ Q c'⟩
    else 0
  have hv := congrArg (fun f : QuiverSchurAlgebra Λ Q d ↦
    ((f v₀ c : parabolicProjectiveModule Λ Q c) :
      QuiverHeckeAlgebra Λ Q (_root_.Quiver.totalDim d))) h0
  simp only [schurIdemp_apply_self, v₀, dite_true, LinearMap.zero_apply, ZeroMemClass.coe_zero,
    Pi.zero_apply] at hv
  exact parabolicIdemp_ne_zero Λ Q c hv

/-- Over any nontrivial coefficient ring `Λ`, `QuiverSchurAlgebra Λ Q d` is nontrivial for every
dimension vector `d`. -/
theorem nontrivial [Nontrivial Λ] : Nontrivial (QuiverSchurAlgebra Λ Q d) := by
  obtain ⟨c⟩ := nonempty_quiverComposition d
  exact ⟨⟨schurIdemp c, 0, schurIdemp_ne_zero c⟩⟩

/-- Canonical `Λ`-linear map embedding `parabolicInvariantSubmodule Λ c` into the corner
`π_c S_Λ(Q, d) π_c` via right multiplication by `dotAlgHom Λ Q n f` on component `c`. -/
noncomputable def symmPolyEnd (c : QuiverComposition d) :
    parabolicInvariantSubmodule Λ c →ₗ[Λ] QuiverSchurAlgebra Λ Q d where
  toFun f :=
    { toFun := fun v c' ↦ by
        classical
        exact if h : c' = c then
          h ▸ ⟨(v c).1 * QuiverHeckeAlgebra.dotAlgHom Λ Q (_root_.Quiver.totalDim d) f.1, by
            rw [mem_parabolicProjectiveModule_iff, mul_assoc,
              ← (commute_parabolicIdemp_dotAlgHom Λ Q f.2).eq, ← mul_assoc,
              (mem_parabolicProjectiveModule_iff Λ Q).mp (v c).2]⟩
        else 0
      map_add' := fun u v ↦ funext fun c' ↦ by
        classical
        by_cases h : c' = c
        · subst h; ext; simp [add_mul]
        · simp [h]
      map_smul' := fun a v ↦ funext fun c' ↦ by
        classical
        by_cases h : c' = c
        · subst h; ext; simp [smul_eq_mul, mul_assoc]
        · simp [h] }
  map_add' f g := by
    ext v c'
    classical
    by_cases h : c' = c
    · subst c'; simp [map_add, mul_add]
    · simp [h]
  map_smul' r f := by
    ext v c'
    classical
    by_cases h : c' = c
    · subst c'; simp [map_smul]
    · simp [h]

/-- Evaluation of `symmPolyEnd c f` at component `c`. -/
@[simp, grind =]
theorem symmPolyEnd_apply_self (c : QuiverComposition d) (f : parabolicInvariantSubmodule Λ c)
    (v : ParabolicKLRModule Λ Q d) :
    (symmPolyEnd (Λ := Λ) (Q := Q) c f v c :
        QuiverHeckeAlgebra Λ Q (_root_.Quiver.totalDim d)) =
      (v c).1 * QuiverHeckeAlgebra.dotAlgHom Λ Q (_root_.Quiver.totalDim d) f.1 := by
  classical
  change ((if h : c = c then
    h ▸ (⟨(v c).1 * QuiverHeckeAlgebra.dotAlgHom Λ Q _ f.1,
      by rw [mem_parabolicProjectiveModule_iff, mul_assoc,
        ← (commute_parabolicIdemp_dotAlgHom Λ Q f.2).eq, ← mul_assoc,
        (mem_parabolicProjectiveModule_iff Λ Q).mp (v c).2]⟩ :
      parabolicProjectiveModule Λ Q c)
    else 0) : parabolicProjectiveModule Λ Q c).1 = _
  simp

/-- Evaluation of `symmPolyEnd c f` at a distinct component `c' ≠ c`. -/
@[simp, grind =]
theorem symmPolyEnd_apply_of_ne {c c' : QuiverComposition d} (h : c' ≠ c)
    (f : parabolicInvariantSubmodule Λ c) (v : ParabolicKLRModule Λ Q d) :
    symmPolyEnd (Λ := Λ) (Q := Q) c f v c' = 0 := by
  classical
  change (if h' : c' = c then _ else 0) = 0
  simp [h]

/-- Over any commutative ring `Λ`, `symmPolyEnd c` injects `parabolicInvariantSubmodule Λ c` into
`QuiverSchurAlgebra Λ Q d`. -/
theorem symmPolyEnd_injective (c : QuiverComposition d) :
    Function.Injective (symmPolyEnd (Λ := Λ) (Q := Q) c) := by
  classical
  intro f₁ f₂ hEq
  let v₀ : ParabolicKLRModule Λ Q d := fun c' ↦
    if _h : c' = c then
      ⟨parabolicIdemp Λ Q c', parabolicIdemp_mem_parabolicProjectiveModule Λ Q c'⟩
    else 0
  have h1 := congrArg (fun Φ : QuiverSchurAlgebra Λ Q d ↦
    ((Φ v₀ c : parabolicProjectiveModule Λ Q c) :
      QuiverHeckeAlgebra Λ Q (_root_.Quiver.totalDim d))) hEq
  simp only [symmPolyEnd_apply_self, v₀, dite_true] at h1
  have h2 := congrArg (fun x : QuiverHeckeAlgebra Λ Q (_root_.Quiver.totalDim d) ↦
    QuiverHeckeAlgebra.polyRep Λ Q (_root_.Quiver.totalDim d) x
      (Pi.single (compWord c) (parabolicStaircasePoly Λ c)) (compWord c)) h1
  rw [(commute_parabolicIdemp_dotAlgHom Λ Q f₁.2).eq,
    (commute_parabolicIdemp_dotAlgHom Λ Q f₂.2).eq] at h2
  simp only [map_mul, mul_apply_eq_comp, polyRep_parabolicIdemp_staircase,
    QuiverHeckeAlgebra.polyRep_dotAlgHom, QuiverHeckeAlgebra.polyEndMul_single,
    Pi.single_eq_same] at h2
  rw [mul_comm f₁.1, mul_comm f₂.1] at h2
  exact Subtype.ext (isLeftRegular_parabolicStaircasePoly Λ c h2)

end QuiverSchurAlgebra

/-! ### Unconditional Non-Vacuity & Strict Non-Collapse Witness -/

private example :
    have : NilHecke.IsParameterMatrix (QuiverHecke.varSwap ℤ).toRingHom
        (0 : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin 2) ℤ)) :=
      ⟨fun _ ↦ rfl, fun _ _ ↦ (map_zero _).symm⟩
    let c₂ : QuiverComposition (fun _ : Fin 1 ↦ 2) :=
      { steps := [fun _ ↦ 2]
        step_ne_zero := by
          intro s hs h0
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          exact absurd (congrFun (hs ▸ h0) 0) (by decide)
        sum_eq := by ext i; simp }
    let c₁₁ : QuiverComposition (fun _ : Fin 1 ↦ 2) :=
      { steps := [fun _ ↦ 1, fun _ ↦ 1]
        step_ne_zero := by
          intro s hs h0
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl <;> exact absurd (congrFun h0 0) (by decide)
        sum_eq := by ext i; simp }
    parabolicProjectiveModule ℤ (0 : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin 2) ℤ)) c₂ <
      parabolicProjectiveModule ℤ (0 : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin 2) ℤ)) c₁₁ ∧
    Nontrivial (QuiverSchurAlgebra ℤ
      (0 : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin 2) ℤ)) (fun _ : Fin 1 ↦ 2)) := by
  have : NilHecke.IsParameterMatrix (QuiverHecke.varSwap ℤ).toRingHom
      (0 : Matrix (Fin 1) (Fin 1) (MvPolynomial (Fin 2) ℤ)) :=
    ⟨fun _ ↦ rfl, fun _ _ ↦ (map_zero _).symm⟩
  let c₂ : QuiverComposition (fun _ : Fin 1 ↦ 2) :=
    { steps := [fun _ ↦ 2]
      step_ne_zero := by
        intro s hs h0
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        exact absurd (congrFun (hs ▸ h0) 0) (by decide)
      sum_eq := by ext i; simp }
  let c₁₁ : QuiverComposition (fun _ : Fin 1 ↦ 2) :=
    { steps := [fun _ ↦ 1, fun _ ↦ 1]
      step_ne_zero := by
        intro s hs h0
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> exact absurd (congrFun h0 0) (by decide)
      sum_eq := by ext i; simp }
  refine ⟨?_, QuiverSchurAlgebra.nontrivial⟩
  have hcomp : IsCompleteComposition c₁₁ := by
    rw [isCompleteComposition_iff]
    intro s hs
    simp only [c₁₁, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp [_root_.Quiver.totalDim_apply]
  have hword : compWord c₂ = compWord c₁₁ := funext fun _ ↦ Subsingleton.elim _ _
  rw [parabolicProjectiveModule_eq_e_of_isComplete ℤ 0 hcomp, ← hword]
  refine parabolicProjectiveModule_lt_e_of_ne_bot ℤ 0 ?_
  intro hbot
  have hle := (parabolicYoungSubgroup_eq_bot_iff c₂).mp hbot
  have h0mem : (⟨0, by simp [c₂]⟩, (0 : Fin 1)) ∈ compBlockKeys c₂ := by
    rw [compBlockKeys, List.mem_flatMap]
    refine ⟨⟨0, by simp [c₂]⟩, List.mem_finRange _, List.mem_map.mpr ⟨0, ?_, rfl⟩⟩
    exact (Finset.mem_sort _).mpr (Finset.mem_univ 0)
  obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem h0mem
  have hval : c₂.steps[(compBlockKeys c₂)[k].1] (compBlockKeys c₂)[k].2 =
      c₂.steps[(⟨0, by simp [c₂]⟩ : Fin c₂.steps.length)] (0 : Fin 1) :=
    congrArg (fun p : Fin c₂.steps.length × Fin 1 ↦ c₂.steps[p.1] p.2) hkeq
  have hk' : k < (compBlockSizes c₂).length := by simpa [compBlockSizes] using hk
  have hsz := hle ⟨k, hk'⟩
  have hget : (compBlockSizes c₂)[k]'hk' =
      c₂.steps[(compBlockKeys c₂)[k].1] (compBlockKeys c₂)[k].2 := by
    simp [compBlockSizes]
  have h2 : c₂.steps[(⟨0, by simp [c₂]⟩ : Fin c₂.steps.length)] (0 : Fin 1) = 2 := rfl
  rw [blockSize, hget, hval, h2] at hsz
  omega

end QuiverSchurAlgebra

end PaperLib.RepresentationTheory
