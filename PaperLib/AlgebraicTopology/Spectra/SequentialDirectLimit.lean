module

public import Mathlib.Algebra.Colimit.DirectLimit

/-!
# Step-Generated Sequential Direct Limits and Eventual Stabilization

Step-generated sequential direct systems of abelian groups `(A_n, g_n)_{n ∈ ℕ}` and their
sequential direct limits `PaperLib.AddCommGroup.StepDirectLimit A g` on Mathlib's
`_root_.DirectLimit`: iterated transition homomorphisms `stepTransition`, canonical insertions
`of`, universal lifts `lift`, induced maps `map`, stagewise equivalences `congrAddEquiv`,
eventual stabilization `ofAddEquivOfEventuallyBijective`, cofinal index shifts
`shiftAddEquiv`/`shiftRightAddEquiv`/`shiftOneAddEquiv`, the step-map isomorphism
`stepMapAddEquiv`, eventual-bijectivity transfer for `map`, and `[Nontrivial]` separation
witnesses on `ℤ`.

## Main definitions

* `PaperLib.AddCommGroup.stepTransition`,
  `PaperLib.AddCommGroup.instDirectedSystemStepTransition`: iterated transition homomorphisms and
  the resulting `ℕ`-indexed directed system.
* `PaperLib.AddCommGroup.StepDirectLimit`, `PaperLib.AddCommGroup.StepDirectLimit.of`,
  `PaperLib.AddCommGroup.StepDirectLimit.lift`, `PaperLib.AddCommGroup.StepDirectLimit.map`,
  `PaperLib.AddCommGroup.StepDirectLimit.congrAddEquiv`,
  `PaperLib.AddCommGroup.StepDirectLimit.ofAddEquivOfEventuallyBijective`,
  `PaperLib.AddCommGroup.StepDirectLimit.shiftAddEquiv`,
  `PaperLib.AddCommGroup.StepDirectLimit.shiftRightAddEquiv`,
  `PaperLib.AddCommGroup.StepDirectLimit.shiftOneAddEquiv`,
  `PaperLib.AddCommGroup.StepDirectLimit.stepMapAddEquiv`: step-generated sequential direct
  limits, universal properties, functorial maps, cofinal shift equivalences, and step
  isomorphism.
* `PaperLib.AddCommGroup.StepDirectLimit.intZeroAtZeroStep`,
  `PaperLib.AddCommGroup.StepDirectLimit.intDoublingStep`: explicit step systems on `ℤ` providing
  `[Nontrivial]` separation witnesses.

## Main results

* `PaperLib.AddCommGroup.StepDirectLimit.of_eq_of_iff`,
  `PaperLib.AddCommGroup.StepDirectLimit.of_eq_zero_iff`: eventual-equality and eventual-zero
  characterizations in sequential direct limits.
* `PaperLib.AddCommGroup.StepDirectLimit.bijective_of_of_eventually_bijective`,
  `PaperLib.AddCommGroup.StepDirectLimit.bijective_stepMap`,
  `PaperLib.AddCommGroup.StepDirectLimit.bijective_map_of_eventually_bijective`: eventual
  stabilization, self-equivalence of the step shift, and eventual-bijectivity transfer under `map`
  (proved under standard Lean axioms).
* `PaperLib.AddCommGroup.StepDirectLimit.not_surjective_of_intZeroAtZeroStep_zero`,
  `PaperLib.AddCommGroup.StepDirectLimit.not_injective_of_intZeroAtZeroStep_zero`,
  `PaperLib.AddCommGroup.StepDirectLimit.not_surjective_of_intDoublingStep`: non-stabilization and
  sharpness witnesses on `ℤ`.

## References

* S. Eilenberg and N. Steenrod, *Foundations of Algebraic Topology*, Princeton Univ. Press, 1952,
  Chapter VIII, doi:10.1515/9781400877492.
* J. J. Rotman, *An Introduction to Homological Algebra*, 2nd ed., Springer, 2009,
  doi:10.1007/b98977.
* S. Lang, *Algebra*, 3rd ed., Springer, 2002, doi:10.1007/978-1-4613-0041-0,
  ISBN 978-0-387-95385-4.
-/

public section
noncomputable section

universe u v w

namespace PaperLib.AddCommGroup
section StepTransition
variable {A : ℕ → Type u} [∀ n, AddCommGroup (A n)] (g : ∀ n, A n →+ A (n + 1))

/-- Iterated transition homomorphism $g_{i, j} \colon A_i \to A_j$ ($i \le j$) of $(A_n, g_n)$. -/
@[expose] def stepTransition : ∀ {i j : ℕ}, i ≤ j → (A i →+ A j)
  | i, 0, hij => (Nat.eq_zero_of_le_zero hij) ▸ AddMonoidHom.id (A i)
  | i, j + 1, hij =>
    if h : i = j + 1 then h ▸ AddMonoidHom.id (A i)
    else (g j).comp (stepTransition (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hij h)))

/-- Identity transition law $g_{i, i} = \mathrm{id}_{A_i}$. -/
@[simp, grind =] theorem stepTransition_rfl (i : ℕ) :
    stepTransition g (le_refl i) = AddMonoidHom.id (A i) := by cases i <;> simp [stepTransition]

/-- Right-step recursion $g_{i, j+1} = g_j \circ g_{i, j}$ for $i \le j$. -/
theorem stepTransition_succ {i j : ℕ} (hij : i ≤ j) :
    stepTransition g (Nat.le_succ_of_le hij) = (g j).comp (stepTransition g hij) := by
  have hne : i ≠ j + 1 := by omega
  simp [stepTransition, hne]

/-- Single-step identity $g_{n, n+1} = g_n$. -/
@[simp, grind =] theorem stepTransition_single (n : ℕ) :
    stepTransition g (Nat.le_succ n) = g n := by
  rw [stepTransition_succ g (le_refl n), stepTransition_rfl, AddMonoidHom.comp_id]

/-- Left-step recursion $g_{i+1, j} \circ g_i = g_{i, j}$ for $i + 1 \le j$. -/
theorem stepTransition_succ_left {i j : ℕ} (hij : i + 1 ≤ j) :
    (stepTransition g hij).comp (g i) = stepTransition g (Nat.le_of_succ_le hij) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases h : i + 1 = j + 1
    · obtain rfl : i = j := by omega
      rw [stepTransition_rfl, AddMonoidHom.id_comp, stepTransition_single]
    · have hij' : i + 1 ≤ j := by omega
      rw [stepTransition_succ g hij', AddMonoidHom.comp_assoc, ih hij',
        ← stepTransition_succ g (Nat.le_of_succ_le hij')]

/-- Composition law $g_{j, k} \circ g_{i, j} = g_{i, k}$ for $i \le j \le k$. -/
@[simp, grind =] theorem stepTransition_comp {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (stepTransition g hjk).comp (stepTransition g hij) = stepTransition g (hij.trans hjk) := by
  induction k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hjk; obtain rfl := Nat.eq_zero_of_le_zero hij
    rw [stepTransition_rfl, AddMonoidHom.id_comp]
  | succ k ih =>
    by_cases h : j = k + 1
    · subst h; rw [stepTransition_rfl, AddMonoidHom.id_comp]
    · have hjk' : j ≤ k := by omega
      rw [stepTransition_succ g hjk', AddMonoidHom.comp_assoc, ih hjk',
        ← stepTransition_succ g (hij.trans hjk')]

/-- Pointwise composition law $g_{j, k}(g_{i, j}(x)) = g_{i, k}(x)$ for $i \le j \le k$. -/
@[simp, grind =] theorem stepTransition_comp_apply {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k)
    (x : A i) : stepTransition g hjk (stepTransition g hij x) =
      stepTransition g (hij.trans hjk) x := DFunLike.congr_fun (stepTransition_comp g hij hjk) x

/-- Iterated transitions `stepTransition g` form an $\mathbb{N}$-indexed directed system. -/
instance instDirectedSystemStepTransition :
    DirectedSystem A (fun _ _ hij ↦ stepTransition g hij) where
  map_self i := DFunLike.congr_fun (stepTransition_rfl g i)
  map_map {_ _ _} hij hjk := stepTransition_comp_apply g hij hjk

/-- If $g_n$ is bijective for all $n \ge N$, then $g_{i, j}$ is bijective for $N \le i \le j$. -/
theorem bijective_stepTransition_of_ge {N : ℕ} (hg : ∀ n, N ≤ n → Function.Bijective (g n))
    {i j : ℕ} (hi : N ≤ i) (hij : i ≤ j) : Function.Bijective (stepTransition g hij) := by
  induction j with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hij; rw [stepTransition_rfl]; exact Function.bijective_id
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h; rw [stepTransition_rfl]; exact Function.bijective_id
    · have hij' : i ≤ j := by omega
      rw [stepTransition_succ g hij', AddMonoidHom.coe_comp]
      exact (hg j (hi.trans hij')).comp (ih hij')
end StepTransition

/-- Sequential direct limit abelian group $\varinjlim_{n \in \mathbb{N}} (A_n, g_n)$. -/
abbrev StepDirectLimit (A : ℕ → Type u) [∀ n, AddCommGroup (A n)]
    (g : ∀ n, A n →+ A (n + 1)) : Type u :=
  _root_.DirectLimit A (fun _ _ hij ↦ stepTransition g hij)

namespace StepDirectLimit
section Basic
variable (A : ℕ → Type u) [∀ n, AddCommGroup (A n)] (g : ∀ n, A n →+ A (n + 1))

/-- Canonical colimit insertion $\iota_i \colon A_i \to \varinjlim_n (A_n, g_n)$. -/
@[expose] def of (i : ℕ) : A i →+ StepDirectLimit A g where
  toFun x := Quotient.mk (_root_.DirectLimit.setoid (fun _ _ hij ↦ stepTransition g hij)) ⟨i, x⟩
  map_zero' := (_root_.DirectLimit.zero_def (f := fun _ _ hij ↦ stepTransition g hij) i).symm
  map_add' x y :=
    (_root_.DirectLimit.add_def (f := fun _ _ hij ↦ stepTransition g hij) i x y).symm

/-- Definitional quotient-class formula for `StepDirectLimit.of A g i x`. -/
theorem of_def (i : ℕ) (x : A i) :
    of A g i x =
      Quotient.mk (_root_.DirectLimit.setoid (fun _ _ hij ↦ stepTransition g hij)) ⟨i, x⟩ := rfl

variable {A g}

/-- Multi-step colimit compatibility $\iota_j(g_{i, j}(x)) = \iota_i(x)$ for $i \le j$. -/
theorem of_stepTransition {i j : ℕ} (hij : i ≤ j) (x : A i) :
    of A g j (stepTransition g hij x) = of A g i x :=
  (_root_.DirectLimit.eq_of_le (F := A) (f := fun _ _ h ↦ stepTransition g h)
    (⟨i, x⟩ : Σ n, A n) j hij).symm

/-- Homomorphism form of multi-step colimit compatibility $\iota_j \circ g_{i, j} = \iota_i$. -/
@[simp, grind =] theorem of_comp_stepTransition {i j : ℕ} (hij : i ≤ j) :
    (of A g j).comp (stepTransition g hij) = of A g i := AddMonoidHom.ext (of_stepTransition hij)

/-- Single-step colimit compatibility $\iota_{n+1}(g_n(x)) = \iota_n(x)$. -/
@[simp, grind =] theorem of_step (n : ℕ) (x : A n) : of A g (n + 1) (g n x) = of A g n x := by
  simpa [stepTransition_single] using of_stepTransition (g := g) (Nat.le_succ n) x

/-- Homomorphism form of single-step colimit compatibility $\iota_{n+1} \circ g_n = \iota_n$. -/
@[simp, grind =] theorem of_comp_step (n : ℕ) : (of A g (n + 1)).comp (g n) = of A g n :=
  AddMonoidHom.ext (of_step n)

/-- Every element of `StepDirectLimit A g` comes from some finite stage `i`. -/
theorem exists_of (z : StepDirectLimit A g) : ∃ i x, of A g i x = z :=
  let ⟨i, x, hx⟩ := _root_.DirectLimit.exists_eq_mk (F := A) (fun _ _ hij ↦ stepTransition g hij) z
  ⟨i, x, hx.symm⟩

/-- Equality criterion in `StepDirectLimit A g` via agreement at a common later stage. -/
theorem of_eq_of_iff {i j : ℕ} {x : A i} {y : A j} :
    of A g i x = of A g j y ↔
      ∃ (k : ℕ) (hik : i ≤ k) (hjk : j ≤ k), stepTransition g hik x = stepTransition g hjk y := by
  change Quotient.mk (_root_.DirectLimit.setoid (fun _ _ h ↦ stepTransition g h)) ⟨i, x⟩ =
    Quotient.mk (_root_.DirectLimit.setoid (fun _ _ h ↦ stepTransition g h)) ⟨j, y⟩ ↔ _
  rw [Quotient.eq]; rfl

/-- Kernel criterion in `StepDirectLimit A g`: $\iota_i(x) = 0$ iff $g_{i, k}(x) = 0$ ($k \ge i$).
-/
theorem of_eq_zero_iff {i : ℕ} {x : A i} :
    of A g i x = 0 ↔ ∃ (k : ℕ) (hik : i ≤ k), stepTransition g hik x = 0 := by
  rw [← map_zero (of A g i), of_eq_of_iff]
  exact ⟨fun ⟨k, hik, _, hk⟩ ↦ ⟨k, hik, by simpa using hk⟩,
    fun ⟨k, hik, hk⟩ ↦ ⟨k, hik, hik, by simpa using hk⟩⟩

/-- Homomorphisms out of `StepDirectLimit A g` are uniquely determined on colimit insertions. -/
@[ext] theorem hom_ext {P : Type v} [AddCommGroup P] {φ₁ φ₂ : StepDirectLimit A g →+ P}
    (h : ∀ i, φ₁.comp (of A g i) = φ₂.comp (of A g i)) : φ₁ = φ₂ := by
  ext z; obtain ⟨i, x, rfl⟩ := exists_of z; exact DFunLike.congr_fun (h i) x

variable (A g) in
/-- Universal lift out of `StepDirectLimit A g` from $f_n \colon A_n \to P$ with
$f_{n+1} \circ g_n = f_n$. -/
@[expose] def lift {P : Type v} [AddCommGroup P] (f : ∀ n, A n →+ P)
    (hf : ∀ n x, f (n + 1) (g n x) = f n x) : StepDirectLimit A g →+ P where
  toFun := _root_.DirectLimit.lift (F := A) (fun _ _ hij ↦ stepTransition g hij) (fun n x ↦ f n x)
    fun i j hij x ↦ by
      induction j with
      | zero => obtain rfl := Nat.eq_zero_of_le_zero hij; simp
      | succ j ih =>
        by_cases h : i = j + 1
        · subst h; simp
        · have hij' : i ≤ j := by omega
          rw [stepTransition_succ g hij', AddMonoidHom.comp_apply, hf j]; exact ih hij'
  map_zero' := _root_.DirectLimit.lift_zero (f := fun _ _ hij ↦ stepTransition g hij) _ _
  map_add' := _root_.DirectLimit.lift_add (f := fun _ _ hij ↦ stepTransition g hij) _ _

/-- Evaluation of `StepDirectLimit.lift` on a canonical colimit generator `of A g i x`. -/
@[simp, grind =] theorem lift_of {P : Type v} [AddCommGroup P] (f : ∀ n, A n →+ P)
    (hf : ∀ n x, f (n + 1) (g n x) = f n x) (i : ℕ) (x : A i) :
    lift A g f hf (of A g i x) = f i x := rfl

/-- Composition of `StepDirectLimit.lift` with the stage-`i` colimit insertion `of A g i`. -/
@[simp, grind =] theorem lift_comp_of {P : Type v} [AddCommGroup P] (f : ∀ n, A n →+ P)
    (hf : ∀ n x, f (n + 1) (g n x) = f n x) (i : ℕ) :
    (lift A g f hf).comp (of A g i) = f i := AddMonoidHom.ext (lift_of f hf i)

/-- Uniqueness of `StepDirectLimit.lift`. -/
theorem eq_lift_of_comp_of {P : Type v} [AddCommGroup P] (f : ∀ n, A n →+ P)
    (hf : ∀ n x, f (n + 1) (g n x) = f n x) {ψ : StepDirectLimit A g →+ P}
    (hψ : ∀ i, ψ.comp (of A g i) = f i) : ψ = lift A g f hf :=
  hom_ext fun i ↦ (hψ i).trans (lift_comp_of f hf i).symm

/-- Induced homomorphism $\varinjlim_n \varphi_n$ from $\varphi_n \colon A_n \to B_n$ commuting
with transition steps. -/
@[expose] def map {B : ℕ → Type v} [∀ n, AddCommGroup (B n)] {h : ∀ n, B n →+ B (n + 1)}
    (φ : ∀ n, A n →+ B n) (hφ : ∀ n, (h n).comp (φ n) = (φ (n + 1)).comp (g n)) :
    StepDirectLimit A g →+ StepDirectLimit B h :=
  lift A g (fun n ↦ (of B h n).comp (φ n)) fun n x ↦ by
    have hnx := DFunLike.congr_fun (hφ n) x
    simp only [AddMonoidHom.coe_comp, Function.comp_apply] at hnx ⊢; rw [← hnx, of_step]

/-- Definitional formula expressing `StepDirectLimit.map` via `StepDirectLimit.lift`. -/
theorem map_def {B : ℕ → Type v} [∀ n, AddCommGroup (B n)] {h : ∀ n, B n →+ B (n + 1)}
    (φ : ∀ n, A n →+ B n) (hφ : ∀ n, (h n).comp (φ n) = (φ (n + 1)).comp (g n)) :
    map φ hφ = lift A g (fun n ↦ (of B h n).comp (φ n)) (fun n x ↦ by
      have hnx := DFunLike.congr_fun (hφ n) x
      simp only [AddMonoidHom.coe_comp, Function.comp_apply] at hnx ⊢; rw [← hnx, of_step]) := rfl

/-- Evaluation of `StepDirectLimit.map` on a colimit generator `of A g i x`. -/
@[simp, grind =] theorem map_of {B : ℕ → Type v} [∀ n, AddCommGroup (B n)]
    {h : ∀ n, B n →+ B (n + 1)} (φ : ∀ n, A n →+ B n)
    (hφ : ∀ n, (h n).comp (φ n) = (φ (n + 1)).comp (g n)) (i : ℕ) (x : A i) :
    map φ hφ (of A g i x) = of B h i (φ i x) := rfl

/-- Composition of `StepDirectLimit.map` with the stage-`i` colimit insertion `of A g i`. -/
@[simp, grind =] theorem map_comp_of {B : ℕ → Type v} [∀ n, AddCommGroup (B n)]
    {h : ∀ n, B n →+ B (n + 1)} (φ : ∀ n, A n →+ B n)
    (hφ : ∀ n, (h n).comp (φ n) = (φ (n + 1)).comp (g n)) (i : ℕ) :
    (map φ hφ).comp (of A g i) = (of B h i).comp (φ i) := AddMonoidHom.ext (map_of φ hφ i)

/-- Uniqueness of the induced direct-limit homomorphism `StepDirectLimit.map`. -/
theorem eq_map_of_comp_of {B : ℕ → Type v} [∀ n, AddCommGroup (B n)] {h : ∀ n, B n →+ B (n + 1)}
    (φ : ∀ n, A n →+ B n) (hφ : ∀ n, (h n).comp (φ n) = (φ (n + 1)).comp (g n))
    {ψ : StepDirectLimit A g →+ StepDirectLimit B h}
    (hψ : ∀ i, ψ.comp (of A g i) = (of B h i).comp (φ i)) : ψ = map φ hφ :=
  hom_ext fun i ↦ (hψ i).trans (map_comp_of φ hφ i).symm

/-- Functorial identity law for `StepDirectLimit.map`. -/
@[simp, grind =] theorem map_id :
    map (A := A) (g := g) (fun n ↦ AddMonoidHom.id (A n))
      (fun n ↦ by rw [AddMonoidHom.comp_id, AddMonoidHom.id_comp]) =
      AddMonoidHom.id (StepDirectLimit A g) :=
  (eq_map_of_comp_of _ _ fun i ↦ by rw [AddMonoidHom.id_comp, AddMonoidHom.comp_id]).symm

/-- Functorial composition law for `StepDirectLimit.map`. -/
@[simp, grind =] theorem map_comp {B : ℕ → Type v} {C : ℕ → Type w}
    [∀ n, AddCommGroup (B n)] [∀ n, AddCommGroup (C n)]
    {h : ∀ n, B n →+ B (n + 1)} {k : ∀ n, C n →+ C (n + 1)}
    (ψ : ∀ n, B n →+ C n) (hψ : ∀ n, (k n).comp (ψ n) = (ψ (n + 1)).comp (h n))
    (φ : ∀ n, A n →+ B n) (hφ : ∀ n, (h n).comp (φ n) = (φ (n + 1)).comp (g n)) :
    (map ψ hψ).comp (map φ hφ) = map (fun n ↦ (ψ n).comp (φ n)) (fun n ↦ by
      rw [← AddMonoidHom.comp_assoc, hψ n, AddMonoidHom.comp_assoc, hφ n,
        AddMonoidHom.comp_assoc]) :=
  eq_map_of_comp_of _ _ fun i ↦ by
    rw [AddMonoidHom.comp_assoc, map_comp_of, ← AddMonoidHom.comp_assoc, map_comp_of,
      AddMonoidHom.comp_assoc]

/-- Stagewise additive equivalences commuting with step maps induce an equivalence of direct
limits. -/
@[expose] def congrAddEquiv {B : ℕ → Type v} [∀ n, AddCommGroup (B n)] {h : ∀ n, B n →+ B (n + 1)}
    (e : ∀ n, A n ≃+ B n)
    (he : ∀ n, (h n).comp (e n).toAddMonoidHom = (e (n + 1)).toAddMonoidHom.comp (g n)) :
    StepDirectLimit A g ≃+ StepDirectLimit B h :=
  have he_symm (n : ℕ) :
      (g n).comp (e n).symm.toAddMonoidHom = (e (n + 1)).symm.toAddMonoidHom.comp (h n) := by
    ext y; apply (e (n + 1)).injective
    have hy := DFunLike.congr_fun (he n) ((e n).symm y)
    simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply,
      AddEquiv.apply_symm_apply] at hy ⊢; exact hy.symm
  AddMonoidHom.toAddEquiv (map (fun n ↦ (e n).toAddMonoidHom) he)
    (map (fun n ↦ (e n).symm.toAddMonoidHom) he_symm)
    (hom_ext fun i ↦ by ext x; simp) (hom_ext fun i ↦ by ext y; simp)

/-- Forward action of `StepDirectLimit.congrAddEquiv` on a colimit generator. -/
@[simp, grind =] theorem congrAddEquiv_of {B : ℕ → Type v} [∀ n, AddCommGroup (B n)]
    {h : ∀ n, B n →+ B (n + 1)} (e : ∀ n, A n ≃+ B n)
    (he : ∀ n, (h n).comp (e n).toAddMonoidHom = (e (n + 1)).toAddMonoidHom.comp (g n))
    (i : ℕ) (x : A i) : congrAddEquiv e he (of A g i x) = of B h i (e i x) := rfl

/-- Inverse action of `StepDirectLimit.congrAddEquiv` on a colimit generator. -/
@[simp, grind =] theorem congrAddEquiv_symm_of {B : ℕ → Type v} [∀ n, AddCommGroup (B n)]
    {h : ∀ n, B n →+ B (n + 1)} (e : ∀ n, A n ≃+ B n)
    (he : ∀ n, (h n).comp (e n).toAddMonoidHom = (e (n + 1)).toAddMonoidHom.comp (g n))
    (i : ℕ) (y : B i) : (congrAddEquiv e he).symm (of B h i y) = of A g i ((e i).symm y) := rfl
end Basic

section StabilizationAndShift
variable {A : ℕ → Type u} [∀ n, AddCommGroup (A n)] {g : ∀ n, A n →+ A (n + 1)}

/-- Eventual stabilization: if $g_n$ is bijective for all $n \ge N$, then $\iota_m$ is bijective
for every $m \ge N$. -/
theorem bijective_of_of_eventually_bijective {N : ℕ}
    (hg : ∀ n, N ≤ n → Function.Bijective (g n)) {m : ℕ} (hm : N ≤ m) :
    Function.Bijective (of A g m) := by
  refine ⟨(injective_iff_map_eq_zero (of A g m)).2 fun x hx ↦ ?_, fun z ↦ ?_⟩
  · obtain ⟨k, hmk, hk⟩ := of_eq_zero_iff.1 hx
    exact (bijective_stepTransition_of_ge g hg hm hmk).1 (hk.trans (map_zero _).symm)
  · obtain ⟨i, y, rfl⟩ := exists_of z
    obtain ⟨x, hx⟩ := (bijective_stepTransition_of_ge g hg hm (le_max_right i m)).2
      (stepTransition g (le_max_left i m) y)
    exact ⟨x, (of_stepTransition (le_max_right i m) x).symm.trans
      (by rw [hx, of_stepTransition (le_max_left i m) y])⟩

/-- Bundled additive isomorphism $A_m \simeq_+ \varinjlim_n (A_n, g_n)$ ($m \ge N$) when $g_n$ is
bijective for all $n \ge N$. -/
@[expose] def ofAddEquivOfEventuallyBijective {N : ℕ}
    (hg : ∀ n, N ≤ n → Function.Bijective (g n)) {m : ℕ} (hm : N ≤ m) :
    A m ≃+ StepDirectLimit A g :=
  AddEquiv.ofBijective (of A g m) (bijective_of_of_eventually_bijective hg hm)

/-- Underlying `AddMonoidHom` of `ofAddEquivOfEventuallyBijective` is `of A g m`. -/
@[simp, grind =] theorem coe_ofAddEquivOfEventuallyBijective_toAddMonoidHom {N : ℕ}
    (hg : ∀ n, N ≤ n → Function.Bijective (g n)) {m : ℕ} (hm : N ≤ m) :
    ((ofAddEquivOfEventuallyBijective (A := A) (g := g) hg hm : A m ≃+ StepDirectLimit A g) :
      A m →+ StepDirectLimit A g) = of A g m := rfl

/-- Evaluation of `ofAddEquivOfEventuallyBijective` agrees with `of A g m`. -/
@[simp, grind =] theorem ofAddEquivOfEventuallyBijective_apply {N : ℕ}
    (hg : ∀ n, N ≤ n → Function.Bijective (g n)) {m : ℕ} (hm : N ≤ m) (x : A m) :
    ofAddEquivOfEventuallyBijective (A := A) (g := g) hg hm x = of A g m x := rfl

private def shiftStageInv (A : ℕ → Type u) [∀ n, AddCommGroup (A n)]
    (g : ∀ n, A n →+ A (n + 1)) (d i : ℕ) :
    A i →+ StepDirectLimit (fun n ↦ A (d + n)) (fun n ↦ g (d + n)) :=
  (of (fun n ↦ A (d + n)) (fun n ↦ g (d + n)) (i - min i d)).comp
    (stepTransition g (by omega : i ≤ d + (i - min i d)))

private theorem shiftStageInv_step (A : ℕ → Type u) [∀ n, AddCommGroup (A n)]
    (g : ∀ n, A n →+ A (n + 1)) (d i : ℕ) (x : A i) :
    shiftStageInv A g d (i + 1) (g i x) = shiftStageInv A g d i x := by
  dsimp only [shiftStageInv, AddMonoidHom.coe_comp, Function.comp_apply]
  have haux : ∀ r₁ r₂, r₁ = i + 1 - min (i + 1) d → r₂ = i - min i d →
      ∀ (h₁ : i + 1 ≤ d + r₁) (h₂ : i ≤ d + r₂),
        of (fun n ↦ A (d + n)) (fun n ↦ g (d + n)) r₁ (stepTransition g h₁ (g i x)) =
          of (fun n ↦ A (d + n)) (fun n ↦ g (d + n)) r₂ (stepTransition g h₂ x) := by
    intro r₁ r₂ hr₁ hr₂; by_cases hid : i < d
    · obtain rfl : r₁ = 0 := by omega
      obtain rfl : r₂ = 0 := by omega
      intro h₁ _; exact congrArg (of (fun n ↦ A (d + n)) (fun n ↦ g (d + n)) 0)
        (DFunLike.congr_fun (stepTransition_succ_left g h₁) x)
    · obtain rfl : r₁ = r₂ + 1 := by omega
      intro _ _; obtain rfl : i = d + r₂ := by omega
      rw [stepTransition_rfl, stepTransition_rfl, AddMonoidHom.id_apply, AddMonoidHom.id_apply,
        of_step (A := fun n ↦ A (d + n)) (g := fun n ↦ g (d + n)) r₂ x]
  exact haux _ _ rfl rfl _ _

variable (A g) in
/-- Cofinal index-shift isomorphism $\varinjlim_{n \in \mathbb{N}} (A_{d+n}, g_{d+n}) \simeq_+
\varinjlim_{n \in \mathbb{N}} (A_n, g_n)$ sending $\iota_r^{\mathrm{shift}}(x) \mapsto
\iota_{d+r}(x)$. -/
def shiftAddEquiv (d : ℕ) :
    StepDirectLimit (fun n ↦ A (d + n)) (fun n ↦ g (d + n)) ≃+ StepDirectLimit A g :=
  AddMonoidHom.toAddEquiv
    (lift (fun n ↦ A (d + n)) (fun n ↦ g (d + n)) (fun r ↦ of A g (d + r))
      fun r x ↦ of_step (d + r) x)
    (lift A g (shiftStageInv A g d) (shiftStageInv_step A g d))
    (hom_ext fun r ↦ by
      ext x; simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.id_apply, lift_of]
      dsimp only [shiftStageInv, AddMonoidHom.coe_comp, Function.comp_apply]
      have haux : ∀ s, s = d + r - min (d + r) d → ∀ (hs : d + r ≤ d + s),
          of (fun n ↦ A (d + n)) (fun n ↦ g (d + n)) s (stepTransition g hs x) =
            of (fun n ↦ A (d + n)) (fun n ↦ g (d + n)) r x := by
        intro s hseq; obtain rfl : s = r := by omega
        intro hs; rw [stepTransition_rfl, AddMonoidHom.id_apply]
      exact haux _ rfl _)
    (hom_ext fun i ↦ by
      ext y; simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.id_apply, lift_of]
      dsimp only [shiftStageInv, AddMonoidHom.coe_comp, Function.comp_apply]; rw [lift_of]
      exact of_stepTransition (g := g) (by omega : i ≤ d + (i - min i d)) y)

/-- Forward action of `shiftAddEquiv A g d` on a shifted colimit generator. -/
@[simp, grind =] theorem shiftAddEquiv_of (d r : ℕ) (x : A (d + r)) :
    shiftAddEquiv A g d (of (fun n ↦ A (d + n)) (fun n ↦ g (d + n)) r x) = of A g (d + r) x := by
  dsimp only [shiftAddEquiv]; simp

/-- Inverse action of `shiftAddEquiv A g d` on a colimit generator at index `d + r`. -/
@[simp, grind =] theorem shiftAddEquiv_symm_of_add (d r : ℕ) (x : A (d + r)) :
    (shiftAddEquiv A g d).symm (of A g (d + r) x) =
      of (fun n ↦ A (d + n)) (fun n ↦ g (d + n)) r x := by
  rw [← shiftAddEquiv_of d r x]; exact (shiftAddEquiv A g d).symm_apply_apply _

/-- Inverse formula of `shiftAddEquiv A g d` for $i \le d$:
$\iota_i(y) \mapsto \iota_0^{\mathrm{shift}}(g_{i, d}(y))$. -/
theorem shiftAddEquiv_symm_of_of_le {d i : ℕ} (hid : i ≤ d) (y : A i) :
    (shiftAddEquiv A g d).symm (of A g i y) =
      of (fun n ↦ A (d + n)) (fun n ↦ g (d + n)) 0 (stepTransition g (by omega : i ≤ d + 0) y) := by
  apply (shiftAddEquiv A g d).injective; rw [AddEquiv.apply_symm_apply, shiftAddEquiv_of]
  exact (of_stepTransition (by omega : i ≤ d + 0) y).symm

/-- Inverse formula of `shiftAddEquiv A g d` for $i \ge d$:
$\iota_i(y) \mapsto \iota_{i - d}^{\mathrm{shift}}(y)$ (transported along $i \le d + (i - d)$). -/
theorem shiftAddEquiv_symm_of_of_ge {d i : ℕ} (hdi : d ≤ i) (y : A i) :
    (shiftAddEquiv A g d).symm (of A g i y) =
      of (fun n ↦ A (d + n)) (fun n ↦ g (d + n)) (i - d)
        (stepTransition g (by omega : i ≤ d + (i - d)) y) := by
  apply (shiftAddEquiv A g d).injective; rw [AddEquiv.apply_symm_apply, shiftAddEquiv_of]
  exact (of_stepTransition (by omega : i ≤ d + (i - d)) y).symm

private def natIdxEquiv (A : ℕ → Type u) [∀ n, AddCommGroup (A n)] {a b : ℕ} (h : a = b) :
    A a ≃+ A b := by cases h; exact AddEquiv.refl _

private lemma natIdxEquiv_step (A : ℕ → Type u) [∀ n, AddCommGroup (A n)]
    (g : ∀ n, A n →+ A (n + 1)) (d n : ℕ) :
    (g (d + n)).comp (natIdxEquiv A (Nat.add_comm n d)).toAddMonoidHom =
      (natIdxEquiv A (Nat.add_comm (n + 1) d)).toAddMonoidHom.comp
        (stepTransition g (by omega : n + d ≤ (n + 1) + d)) := by
  ext x; simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply]
  have haux : ∀ u v (h1 : u = d + n) (h2 : v = d + (n + 1)) (hle : u ≤ v) (z : A u),
      g (d + n) (natIdxEquiv A h1 z) = natIdxEquiv A h2 (stepTransition g hle z) := by
    intro u v h1 h2; subst h1; subst h2; intro hle z; rw [stepTransition_single]; rfl
  exact haux (n + d) ((n + 1) + d) (Nat.add_comm n d) (Nat.add_comm (n + 1) d) _ x

variable (A g) in
/-- Right-indexed cofinal shift isomorphism $\varinjlim_n (A_{n+d}, g_{n+d}) \simeq_+
\varinjlim_n (A_n, g_n)$ sending $\iota_r^{\mathrm{shift}}(x) \mapsto \iota_{r+d}(x)$. -/
def shiftRightAddEquiv (d : ℕ) :
    StepDirectLimit (fun n ↦ A (n + d))
      (fun n ↦ stepTransition g (by omega : n + d ≤ (n + 1) + d)) ≃+ StepDirectLimit A g :=
  (congrAddEquiv (fun n ↦ natIdxEquiv A (Nat.add_comm n d)) (natIdxEquiv_step A g d)).trans
    (shiftAddEquiv A g d)

/-- Forward action of `shiftRightAddEquiv A g d` on a shifted colimit generator. -/
@[simp, grind =] theorem shiftRightAddEquiv_of (d r : ℕ) (x : A (r + d)) :
    shiftRightAddEquiv A g d (of (fun n ↦ A (n + d))
      (fun n ↦ stepTransition g (by omega : n + d ≤ (n + 1) + d)) r x) = of A g (r + d) x := by
  dsimp only [shiftRightAddEquiv]
  rw [AddEquiv.trans_apply, congrAddEquiv_of, shiftAddEquiv_of]
  have haux : ∀ {a b : ℕ} (hab : a = b) (z : A a),
      of A g b (natIdxEquiv A hab z) = of A g a z := by intro a b hab z; cases hab; rfl
  exact haux (Nat.add_comm r d) x

/-- Inverse formula of `shiftRightAddEquiv A g d` for $i \le d$:
$\iota_i(y) \mapsto \iota_0^{\mathrm{shift}}(g_{i, d}(y))$. -/
theorem shiftRightAddEquiv_symm_of_of_le {d i : ℕ} (hid : i ≤ d) (y : A i) :
    (shiftRightAddEquiv A g d).symm (of A g i y) =
      of (fun n ↦ A (n + d)) (fun n ↦ stepTransition g (by omega : n + d ≤ (n + 1) + d)) 0
        (stepTransition g (by omega : i ≤ 0 + d) y) := by
  apply (shiftRightAddEquiv A g d).injective; rw [AddEquiv.apply_symm_apply, shiftRightAddEquiv_of]
  exact (of_stepTransition (by omega : i ≤ 0 + d) y).symm

/-- Inverse formula of `shiftRightAddEquiv A g d` for $i \ge d$:
$\iota_i(y) \mapsto \iota_{i - d}^{\mathrm{shift}}(y)$ (transported along $i \le (i - d) + d$). -/
theorem shiftRightAddEquiv_symm_of_of_ge {d i : ℕ} (hdi : d ≤ i) (y : A i) :
    (shiftRightAddEquiv A g d).symm (of A g i y) =
      of (fun n ↦ A (n + d)) (fun n ↦ stepTransition g (by omega : n + d ≤ (n + 1) + d)) (i - d)
        (stepTransition g (by omega : i ≤ (i - d) + d) y) := by
  apply (shiftRightAddEquiv A g d).injective; rw [AddEquiv.apply_symm_apply, shiftRightAddEquiv_of]
  exact (of_stepTransition (by omega : i ≤ (i - d) + d) y).symm

/-- Single-step index shift isomorphism $\varinjlim_n (A_{n+1}, g_{n+1}) \simeq_+
\varinjlim_n (A_n, g_n)$ sending $\iota_r^{\mathrm{shift}}(x) \mapsto \iota_{r+1}(x)$. -/
def shiftOneAddEquiv (A : ℕ → Type u) [∀ n, AddCommGroup (A n)] (g : ∀ n, A n →+ A (n + 1)) :
    StepDirectLimit (fun n ↦ A (n + 1)) (fun n ↦ g (n + 1)) ≃+ StepDirectLimit A g :=
  (congrAddEquiv (fun n ↦ AddEquiv.refl (A (n + 1))) fun n ↦ by
    ext x; simp [stepTransition_single]).trans (shiftRightAddEquiv A g 1)

/-- Forward action of `shiftOneAddEquiv A g` on a shifted colimit generator. -/
@[simp, grind =] theorem shiftOneAddEquiv_of (r : ℕ) (x : A (r + 1)) :
    shiftOneAddEquiv A g (of (fun n ↦ A (n + 1)) (fun n ↦ g (n + 1)) r x) =
      of A g (r + 1) x := by
  dsimp only [shiftOneAddEquiv]; simp

/-- Inverse action of `shiftOneAddEquiv A g` on a colimit generator:
$\iota_i(y) \mapsto \iota_i^{\mathrm{shift}}(g_i(y))$. -/
@[simp, grind =] theorem shiftOneAddEquiv_symm_of (i : ℕ) (y : A i) :
    (shiftOneAddEquiv A g).symm (of A g i y) =
      of (fun n ↦ A (n + 1)) (fun n ↦ g (n + 1)) i (g i y) := by
  apply (shiftOneAddEquiv A g).injective
  rw [AddEquiv.apply_symm_apply, shiftOneAddEquiv_of, of_step]

/-- Precomposing the $1$-shift isomorphism with $\varinjlim_n g_n$ gives the identity on
`StepDirectLimit A g`. -/
@[simp, grind =] theorem shiftOneAddEquiv_comp_stepMap :
    (shiftOneAddEquiv A g : _ →+ _).comp
        (map (A := A) (g := g) (B := fun n ↦ A (n + 1)) (h := fun n ↦ g (n + 1))
          (fun n ↦ g n) (fun _ ↦ rfl)) = AddMonoidHom.id (StepDirectLimit A g) :=
  hom_ext fun n ↦ by ext x; simp

/-- The transition family $g_n \colon A_n \to A_{n+1}$ induces a bijective homomorphism
$\varinjlim_n g_n \colon \varinjlim_n (A_n, g_n) \to \varinjlim_n (A_{n+1}, g_{n+1})$. -/
theorem bijective_stepMap :
    Function.Bijective (map (A := A) (g := g) (B := fun n ↦ A (n + 1)) (h := fun n ↦ g (n + 1))
      (fun n ↦ g n) (fun _ ↦ rfl)) := by
  have hcomp : ⇑(shiftOneAddEquiv A g) ∘
      ⇑(map (A := A) (g := g) (B := fun n ↦ A (n + 1)) (h := fun n ↦ g (n + 1))
        (fun n ↦ g n) (fun _ ↦ rfl)) = id :=
    funext (DFunLike.congr_fun shiftOneAddEquiv_comp_stepMap)
  exact (Function.Bijective.of_comp_iff' (shiftOneAddEquiv A g).bijective _).1
    (hcomp ▸ Function.bijective_id)

variable (A g) in
/-- Bundled additive isomorphism $\varinjlim_n g_n \colon \varinjlim_n (A_n, g_n) \simeq_+
\varinjlim_n (A_{n+1}, g_{n+1})$. -/
@[expose] def stepMapAddEquiv :
    StepDirectLimit A g ≃+ StepDirectLimit (fun n ↦ A (n + 1)) (fun n ↦ g (n + 1)) :=
  AddEquiv.ofBijective
    (map (A := A) (g := g) (B := fun n ↦ A (n + 1)) (h := fun n ↦ g (n + 1))
      (fun n ↦ g n) (fun _ ↦ rfl)) bijective_stepMap

/-- Forward action of `stepMapAddEquiv A g` on a colimit generator. -/
@[simp, grind =] theorem stepMapAddEquiv_of (n : ℕ) (x : A n) :
    stepMapAddEquiv A g (of A g n x) =
      of (fun m ↦ A (m + 1)) (fun m ↦ g (m + 1)) n (g n x) := rfl

/-- Inverse action of `stepMapAddEquiv A g` on a shifted colimit generator. -/
@[simp, grind =] theorem stepMapAddEquiv_symm_of (n : ℕ) (x : A (n + 1)) :
    (stepMapAddEquiv A g).symm (of (fun m ↦ A (m + 1)) (fun m ↦ g (m + 1)) n x) =
      of A g (n + 1) x := by
  apply (stepMapAddEquiv A g).injective; rw [AddEquiv.apply_symm_apply, stepMapAddEquiv_of, of_step]

/-- If $\varphi_n \colon A_n \to B_n$ is bijective for all $n \ge N$, then $\varinjlim_n \varphi_n$
is bijective. -/
theorem bijective_map_of_eventually_bijective {B : ℕ → Type v} [∀ n, AddCommGroup (B n)]
    {h : ∀ n, B n →+ B (n + 1)} (φ : ∀ n, A n →+ B n)
    (hφ : ∀ n, (h n).comp (φ n) = (φ (n + 1)).comp (g n))
    (N : ℕ) (hbij : ∀ n, N ≤ n → Function.Bijective (φ n)) :
    Function.Bijective (map φ hφ) := by
  let eStage : ∀ r, A (N + r) ≃+ B (N + r) := fun r ↦
    AddEquiv.ofBijective (φ (N + r)) (hbij (N + r) (Nat.le_add_right N r))
  have heStage (r : ℕ) : (h (N + r)).comp (eStage r).toAddMonoidHom =
      (eStage (r + 1)).toAddMonoidHom.comp (g (N + r)) := hφ (N + r)
  let eLim := congrAddEquiv eStage heStage
  have hcomm : (map φ hφ).comp (shiftAddEquiv A g N).toAddMonoidHom =
      (shiftAddEquiv B h N).toAddMonoidHom.comp eLim.toAddMonoidHom :=
    hom_ext fun r ↦ by
      ext x
      simp only [AddMonoidHom.coe_comp, AddEquiv.coe_toAddMonoidHom, Function.comp_apply,
        shiftAddEquiv_of, map_of]
      rw [show eLim (of (fun n ↦ A (N + n)) (fun n ↦ g (N + n)) r x) =
          of (fun n ↦ B (N + n)) (fun n ↦ h (N + n)) r (φ (N + r) x) from rfl, shiftAddEquiv_of]
  have hfn : ⇑(map φ hφ) ∘ ⇑(shiftAddEquiv A g N) = ⇑(shiftAddEquiv B h N) ∘ ⇑eLim :=
    funext (DFunLike.congr_fun hcomm)
  exact (Function.Bijective.of_comp_iff _ (shiftAddEquiv A g N).bijective).1
    (hfn ▸ (shiftAddEquiv B h N).bijective.comp eLim.bijective)
end StabilizationAndShift

/-! ### Non-Vacuity and Separation Witnesses on `ℤ` -/

section Witnesses

/-- Step system on `ℤ` with `0` at stage `0` and `AddMonoidHom.id ℤ` for all `n ≥ 1`. -/
@[expose] def intZeroAtZeroStep : ∀ n : ℕ, (fun _ : ℕ ↦ ℤ) n →+ (fun _ : ℕ ↦ ℤ) (n + 1)
  | 0 => 0
  | _ + 1 => AddMonoidHom.id ℤ

/-- Stage-`0` transition map of `intZeroAtZeroStep` is the zero homomorphism. -/
@[simp, grind =] theorem intZeroAtZeroStep_zero : intZeroAtZeroStep 0 = 0 := rfl

/-- Positive-stage transition maps of `intZeroAtZeroStep` are `AddMonoidHom.id ℤ`. -/
@[simp, grind =] theorem intZeroAtZeroStep_succ (k : ℕ) :
    intZeroAtZeroStep (k + 1) = AddMonoidHom.id ℤ := rfl

/-- Every transition step of `intZeroAtZeroStep` from stage `n ≥ 1` onward is bijective. -/
theorem bijective_intZeroAtZeroStep_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    Function.Bijective (intZeroAtZeroStep n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact Function.bijective_id

/-- In `StepDirectLimit (fun _ ↦ ℤ) intZeroAtZeroStep`, the stage-`1` insertion is bijective. -/
theorem bijective_of_intZeroAtZeroStep_one :
    Function.Bijective (of (fun _ ↦ ℤ) intZeroAtZeroStep 1) :=
  bijective_of_of_eventually_bijective (fun _ hn ↦ bijective_intZeroAtZeroStep_of_one_le hn) le_rfl

/-- `StepDirectLimit (fun _ ↦ ℤ) intZeroAtZeroStep` is nontrivial (`≃+ ℤ`). -/
instance instNontrivialIntZeroAtZeroStep :
    Nontrivial (StepDirectLimit (fun _ ↦ ℤ) intZeroAtZeroStep) :=
  bijective_of_intZeroAtZeroStep_one.1.nontrivial

/-- In `StepDirectLimit (fun _ ↦ ℤ) intZeroAtZeroStep`, the stage-`0` insertion is not surjective,
showing sharpness of the threshold `m ≥ N` in `bijective_of_of_eventually_bijective`. -/
theorem not_surjective_of_intZeroAtZeroStep_zero :
    ¬ Function.Surjective (of (fun _ ↦ ℤ) intZeroAtZeroStep 0) := by
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj (of (fun _ ↦ ℤ) intZeroAtZeroStep 1 1)
  have h0 : of (fun _ ↦ ℤ) intZeroAtZeroStep 0 x = 0 := by
    rw [← of_step (A := fun _ ↦ ℤ) (g := intZeroAtZeroStep) 0 x, intZeroAtZeroStep_zero,
      AddMonoidHom.zero_apply, map_zero]
  exact one_ne_zero (bijective_of_intZeroAtZeroStep_one.1
    ((hx.symm.trans h0).trans (map_zero _).symm))

/-- In `StepDirectLimit (fun _ ↦ ℤ) intZeroAtZeroStep`, the stage-`0` insertion is not injective. -/
theorem not_injective_of_intZeroAtZeroStep_zero :
    ¬ Function.Injective (of (fun _ ↦ ℤ) intZeroAtZeroStep 0) := by
  intro hinj
  have h1 : of (fun _ ↦ ℤ) intZeroAtZeroStep 0 1 = of (fun _ ↦ ℤ) intZeroAtZeroStep 0 0 := by
    rw [← of_step (A := fun _ ↦ ℤ) (g := intZeroAtZeroStep) 0 1, intZeroAtZeroStep_zero,
      AddMonoidHom.zero_apply, map_zero, map_zero]
  exact one_ne_zero (hinj h1)

/-- Constant doubling step system `x ↦ 2 • x` on `ℤ` realizing dyadic rationals `ℤ[1/2]`. -/
@[expose] def intDoublingStep : ∀ n : ℕ, (fun _ : ℕ ↦ ℤ) n →+ (fun _ : ℕ ↦ ℤ) (n + 1) :=
  fun _ ↦ nsmulAddMonoidHom 2

/-- Definitional formula for `intDoublingStep n` as `nsmulAddMonoidHom 2`. -/
theorem intDoublingStep_def (n : ℕ) : intDoublingStep n = nsmulAddMonoidHom 2 := rfl

/-- Evaluation formula `intDoublingStep n x = 2 * x`. -/
@[simp, grind =] theorem intDoublingStep_apply (n : ℕ) (x : ℤ) :
    intDoublingStep n x = 2 * x := by simp [intDoublingStep, two_mul]

/-- Explicit formula `(2 : ℤ) ^ (j - i) * x` for iterated transitions of `intDoublingStep`. -/
theorem stepTransition_intDoublingStep_apply {i j : ℕ} (hij : i ≤ j) (x : ℤ) :
    stepTransition intDoublingStep hij x = (2 : ℤ) ^ (j - i) * x := by
  induction j with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hij; simp
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h; simp
    · have hij' : i ≤ j := by omega
      have hsub : j + 1 - i = (j - i) + 1 := by omega
      rw [stepTransition_succ intDoublingStep hij', AddMonoidHom.comp_apply,
        intDoublingStep_apply, ih hij', hsub, pow_succ', mul_assoc]

/-- Every finite-stage colimit insertion into `StepDirectLimit (fun _ ↦ ℤ) intDoublingStep` is
injective. -/
theorem injective_of_intDoublingStep (m : ℕ) :
    Function.Injective (of (fun _ ↦ ℤ) intDoublingStep m) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨k, hmk, hk⟩ := of_eq_zero_iff.1 hx
  rw [stepTransition_intDoublingStep_apply hmk] at hk
  exact (mul_eq_zero.1 hk).resolve_left (pow_ne_zero _ (by decide : (2 : ℤ) ≠ 0))

/-- `StepDirectLimit (fun _ ↦ ℤ) intDoublingStep` is nontrivial. -/
instance instNontrivialIntDoublingStep :
    Nontrivial (StepDirectLimit (fun _ ↦ ℤ) intDoublingStep) :=
  (injective_of_intDoublingStep 0).nontrivial

/-- No finite-stage colimit insertion into `StepDirectLimit (fun _ ↦ ℤ) intDoublingStep` is
surjective. -/
theorem not_surjective_of_intDoublingStep (m : ℕ) :
    ¬ Function.Surjective (of (fun _ ↦ ℤ) intDoublingStep m) := by
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj (of (fun _ ↦ ℤ) intDoublingStep (m + 1) 1)
  obtain ⟨k, hmk, hm1k, hk⟩ := of_eq_of_iff.1 hx
  rw [stepTransition_intDoublingStep_apply hmk, stepTransition_intDoublingStep_apply hm1k] at hk
  have hsub : k - m = (k - (m + 1)) + 1 := by omega
  rw [hsub, pow_succ, mul_assoc] at hk
  have h2x : 2 * x = 1 :=
    mul_left_cancel₀ (pow_ne_zero (k - (m + 1)) (by decide : (2 : ℤ) ≠ 0)) hk
  omega

end Witnesses
end StepDirectLimit
end PaperLib.AddCommGroup
