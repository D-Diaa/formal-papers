module

public import PaperLib.Computability.CommunicationComplexity.BooleanFourier

/-!
# Boolean Hypercube Support Lattices, Coordinate Flips, and Sensitivity

This module develops the foundational support-lattice, binary-enumeration, coordinate-flip, and
sensitivity theory of Boolean functions on arbitrary and finite domains:

1. **True-set and finite support order isomorphisms and binary hypercube enumeration**:
   `BooleanFunction.trueSet` and `BooleanFunction.trueSetOrderIso` identifying
   $(\Omega \to \mathrm{Bool}) \simeq_{\mathrm{ord}} \mathcal{P}(\Omega)$,
   `BooleanFunction.boolSupport` and `BooleanFunction.boolSupportOrderIso` identifying
   $(\iota \to \mathrm{Bool}) \simeq_{\mathrm{ord}} \mathrm{Finset}\,\iota$ on a finite index type
   $\iota$, and the recursive binary expansion equivalence `BooleanFunction.boolCubeEquivFin`
   between $\mathrm{Fin}\,d \to \mathrm{Bool}$ and $\mathrm{Fin}(2^d)$.
2. **Hypercube disjunction and global parity**: the finite Boolean disjunction
   `BooleanFunction.orBool` ($\mathrm{OR}_\iota$) and global parity function
   `BooleanFunction.parity` ($p_\iota$) defined via the Hamming weight $|S(z)| \bmod 2$.
3. **Single-coordinate flips and communication-complexity bridges**: the coordinate negation
   operator `BooleanFunction.flipCoord` ($z^{\oplus i}$) and self-inverse equivalence
   `BooleanFunction.flipCoordEquiv` over any index type with decidable equality, together with
   definitional bridges `BooleanFunction.flipCoord_fin` and `BooleanFunction.flipCoordEquiv_fin` to
   `CommunicationComplexity.flipCoord` and `CommunicationComplexity.flipCoordEquiv` on
   `CommunicationComplexity.Hypercube`.
4. **Pointwise and global Boolean sensitivity and extremal witnesses**: sensitive and insensitive
   coordinate sets (`BooleanFunction.sensitiveCoords`, `BooleanFunction.insensitiveCoords`),
   pointwise and global Boolean sensitivity (`BooleanFunction.pointwiseSensitivity`,
   `BooleanFunction.booleanSensitivity`), disjoint coordinate partition and cardinality identities,
   attainment on the finite hypercube, and sharp extremal witnesses given by constant functions
   (sensitivity $0$), global parity (pointwise and global sensitivity $|\iota|$), and disjunction
   (sensitivity $|\iota|$ at the all-`false` input).

## Main declarations

- `BooleanFunction.trueSet`, `BooleanFunction.trueSetOrderIso`, `BooleanFunction.boolSupport`,
  `BooleanFunction.boolSupportOrderIso`, `BooleanFunction.boolCubeEquivFin`,
  `BooleanFunction.card_boolCube`: true-set and finite support order isomorphisms and recursive
  binary enumeration of the $d$-dimensional hypercube.
- `BooleanFunction.orBool`, `BooleanFunction.parity`: Boolean disjunction and global parity on
  $\iota \to \mathrm{Bool}$.
- `BooleanFunction.flipCoord`, `BooleanFunction.flipCoordEquiv`, `BooleanFunction.flipCoord_fin`,
  `BooleanFunction.flipCoordEquiv_fin`: single-coordinate flip involution on
  $\iota \to \mathrm{Bool}$ and bridges to `CommunicationComplexity.Hypercube`.
- `BooleanFunction.sensitiveCoords`, `BooleanFunction.insensitiveCoords`,
  `BooleanFunction.pointwiseSensitivity`, `BooleanFunction.booleanSensitivity`: sensitive and
  insensitive coordinate sets, pointwise sensitivity $s(f, z)$, and global Boolean sensitivity
  $s(f)$.
- `BooleanFunction.disjoint_sensitiveCoords_insensitiveCoords`,
  `BooleanFunction.sensitiveCoords_union_insensitiveCoords`,
  `BooleanFunction.pointwiseSensitivity_add_card_insensitiveCoords`,
  `BooleanFunction.pointwiseSensitivity_eq_sub_card_insensitiveCoords`,
  `BooleanFunction.pointwiseSensitivity_le_booleanSensitivity`,
  `BooleanFunction.pointwiseSensitivity_le`, `BooleanFunction.booleanSensitivity_le`,
  `BooleanFunction.exists_pointwiseSensitivity_eq_booleanSensitivity`: coordinate partition,
  dimension bounds, and attainment of global sensitivity.
- `BooleanFunction.pointwiseSensitivity_const`, `BooleanFunction.booleanSensitivity_const`,
  `BooleanFunction.parity_flipCoord`, `BooleanFunction.pointwiseSensitivity_parity`,
  `BooleanFunction.booleanSensitivity_parity`, `BooleanFunction.pointwiseSensitivity_orBool_false`,
  `BooleanFunction.booleanSensitivity_orBool`: constant, parity, and disjunction sensitivity
  witnesses.
-/

@[expose] public section

namespace BooleanFunction

/-! ### True-Sets, Finite Supports, and Binary Hypercube Enumeration -/

section TrueSet

variable {Ω : Type*}

/-- The true-set $T(f) := \{x \in \Omega \mid f(x) = \mathrm{true}\}$ of a Boolean function
$f : \Omega \to \mathrm{Bool}$. -/
def trueSet (f : Ω → Bool) : Set Ω :=
  {x | f x = true}

/-- Definitional unfolding of `BooleanFunction.trueSet`. -/
lemma trueSet_def (f : Ω → Bool) :
    trueSet f = {x | f x = true} :=
  rfl

/-- An element $x \in \Omega$ belongs to `BooleanFunction.trueSet` of $f$ if and only if
$f(x) = \mathrm{true}$. -/
@[simp, grind =]
lemma mem_trueSet_iff {f : Ω → Bool} {x : Ω} :
    x ∈ trueSet f ↔ f x = true :=
  Iff.rfl

/-- Two Boolean functions on $\Omega$ are equal if and only if their true-sets
`BooleanFunction.trueSet` are equal. -/
lemma trueSet_inj {f g : Ω → Bool} :
    trueSet f = trueSet g ↔ f = g := by
  refine ⟨fun h ↦ funext fun x ↦ ?_, fun h ↦ by rw [h]⟩
  have hx : x ∈ trueSet f ↔ x ∈ trueSet g := by rw [h]
  simp only [mem_trueSet_iff] at hx
  cases hf : f x <;> cases hg : g x <;> simp_all

/-- In the pointwise partial order on $\Omega \to \mathrm{Bool}$, $f \le g$ holds if and only if
`BooleanFunction.trueSet` satisfies $T(f) \subseteq T(g)$. -/
lemma le_iff_trueSet_subset {f g : Ω → Bool} :
    f ≤ g ↔ trueSet f ⊆ trueSet g := by
  refine ⟨fun h x hx ↦ ?_, fun h x ↦ ?_⟩
  · have hle : f x ≤ g x := h x
    rw [mem_trueSet_iff] at hx ⊢
    cases hg : g x
    · rw [hx, hg] at hle
      exact False.elim ((by decide : ¬ (true ≤ false)) hle)
    · rfl
  · cases hf : f x
    · exact Bool.false_le _
    · rw [h hf]

/-- In the pointwise partial order on $\Omega \to \mathrm{Bool}$, $f < g$ holds if and only if
`BooleanFunction.trueSet` satisfies $T(f) \subset T(g)$. -/
lemma lt_iff_trueSet_ssubset {f g : Ω → Bool} :
    f < g ↔ trueSet f ⊂ trueSet g := by
  rw [lt_iff_le_and_ne, Set.ssubset_iff_subset_ne, le_iff_trueSet_subset, Ne, Ne, trueSet_inj]

/-- The true-set of the constant `false` function on $\Omega$ is empty. -/
@[simp]
lemma trueSet_const_false :
    trueSet (fun _ : Ω ↦ false) = ∅ := by
  ext x
  simp

/-- The true-set of the constant `true` function on $\Omega$ is `Set.univ`. -/
@[simp]
lemma trueSet_const_true :
    trueSet (fun _ : Ω ↦ true) = Set.univ := by
  ext x
  simp

variable (Ω) in
/-- Order isomorphism $(\Omega \to \mathrm{Bool}) \simeq_{\mathrm{ord}} \mathcal{P}(\Omega)$ sending
each Boolean function $f : \Omega \to \mathrm{Bool}$ to its true-set `BooleanFunction.trueSet` and
each subset $U \subseteq \Omega$ to its indicator function. -/
noncomputable def trueSetOrderIso : (Ω → Bool) ≃o Set Ω where
  toFun := trueSet
  invFun U x := by classical exact decide (x ∈ U)
  left_inv f := by
    ext x
    classical
    change decide (x ∈ trueSet f) = f x
    cases hfx : f x <;> simp [trueSet, hfx]
  right_inv U := by
    ext x
    classical
    simp [trueSet]
  map_rel_iff' := le_iff_trueSet_subset

variable (Ω) in
/-- Definitional unfolding of the forward map of `BooleanFunction.trueSetOrderIso`. -/
lemma trueSetOrderIso_def :
    ⇑(trueSetOrderIso Ω) = trueSet :=
  rfl

/-- Applying `BooleanFunction.trueSetOrderIso` to $f$ yields `BooleanFunction.trueSet` of $f$. -/
@[simp, grind =]
lemma trueSetOrderIso_apply (f : Ω → Bool) :
    trueSetOrderIso Ω f = trueSet f :=
  rfl

/-- The inverse of `BooleanFunction.trueSetOrderIso` applied to $U \subseteq \Omega$ evaluates to
`true` at $x \in \Omega$ if and only if $x \in U$. -/
@[simp, grind =]
lemma trueSetOrderIso_symm_apply_eq_true (U : Set Ω) (x : Ω) :
    (trueSetOrderIso Ω).symm U x = true ↔ x ∈ U := by
  change (by classical exact decide (x ∈ U)) = true ↔ x ∈ U
  classical
  exact decide_eq_true_iff

end TrueSet

section BoolSupport

variable {ι : Type*} [Fintype ι]

/-- The finite support $S(z) := \{i \in \iota \mid z_i = \mathrm{true}\}$ of a Boolean
configuration $z : \iota \to \mathrm{Bool}$ on a finite index type $\iota$. -/
def boolSupport (z : ι → Bool) : Finset ι :=
  Finset.univ.filter (fun i ↦ z i = true)

/-- Definitional unfolding of `BooleanFunction.boolSupport`. -/
lemma boolSupport_def (z : ι → Bool) :
    boolSupport z = Finset.univ.filter (fun i ↦ z i = true) :=
  rfl

/-- A coordinate $i \in \iota$ belongs to `BooleanFunction.boolSupport` of $z$ if and only if
$z_i = \mathrm{true}$. -/
@[simp, grind =]
lemma mem_boolSupport_iff {z : ι → Bool} {i : ι} :
    i ∈ boolSupport z ↔ z i = true := by
  simp [boolSupport]

/-- Coercing `BooleanFunction.boolSupport` of $z$ to `Set ι` yields `BooleanFunction.trueSet` of
$z$. -/
@[simp, grind =]
lemma coe_boolSupport (z : ι → Bool) :
    (boolSupport z : Set ι) = trueSet z := by
  ext i
  simp

/-- The finite support of the all-`false` configuration on $\iota$ is empty. -/
@[simp]
lemma boolSupport_const_false :
    boolSupport (fun _ : ι ↦ false) = ∅ := by
  ext i
  simp

/-- The finite support of the all-`true` configuration on $\iota$ is `Finset.univ`. -/
@[simp]
lemma boolSupport_const_true :
    boolSupport (fun _ : ι ↦ true) = Finset.univ := by
  ext i
  simp

/-- Two Boolean configurations on a finite type $\iota$ are equal if and only if their finite
supports `BooleanFunction.boolSupport` are equal. -/
lemma boolSupport_inj {y z : ι → Bool} :
    boolSupport y = boolSupport z ↔ y = z := by
  rw [← Finset.coe_inj, coe_boolSupport, coe_boolSupport, trueSet_inj]

variable (ι) [DecidableEq ι] in
/-- Order isomorphism $(\iota \to \mathrm{Bool}) \simeq_{\mathrm{ord}} \mathrm{Finset}\,\iota$ on a
finite type $\iota$ with decidable equality, sending $z : \iota \to \mathrm{Bool}$ to its finite
support `BooleanFunction.boolSupport` and $A : \mathrm{Finset}\,\iota$ to
`fun i ↦ decide (i ∈ A)`. -/
def boolSupportOrderIso : (ι → Bool) ≃o Finset ι where
  toFun := boolSupport
  invFun A i := decide (i ∈ A)
  left_inv z := by
    ext i
    change decide (i ∈ boolSupport z) = z i
    cases hzi : z i <;> simp [hzi]
  right_inv A := by
    ext i
    simp
  map_rel_iff' := by
    intro y z
    change boolSupport y ⊆ boolSupport z ↔ y ≤ z
    rw [← Finset.coe_subset, coe_boolSupport, coe_boolSupport, ← le_iff_trueSet_subset]

variable (ι) [DecidableEq ι] in
/-- Definitional unfolding of the forward map of `BooleanFunction.boolSupportOrderIso`. -/
lemma boolSupportOrderIso_def :
    ⇑(boolSupportOrderIso ι) = boolSupport :=
  rfl

variable [DecidableEq ι] in
/-- Applying `BooleanFunction.boolSupportOrderIso` to $z$ yields `BooleanFunction.boolSupport` of
$z$. -/
@[simp, grind =]
lemma boolSupportOrderIso_apply (z : ι → Bool) :
    boolSupportOrderIso ι z = boolSupport z :=
  rfl

variable [DecidableEq ι] in
/-- The inverse of `BooleanFunction.boolSupportOrderIso` applied to $A : \mathrm{Finset}\,\iota$
evaluates at coordinate $i \in \iota$ to `decide (i ∈ A)`. -/
@[simp, grind =]
lemma boolSupportOrderIso_symm_apply (A : Finset ι) (i : ι) :
    (boolSupportOrderIso ι).symm A i = decide (i ∈ A) :=
  rfl

variable [DecidableEq ι] in
/-- Membership in `BooleanFunction.boolSupportOrderIso` of $z$ holds if and only if
$z_i = \mathrm{true}$. -/
lemma mem_boolSupportOrderIso_iff {z : ι → Bool} {i : ι} :
    i ∈ boolSupportOrderIso ι z ↔ z i = true := by
  simp

end BoolSupport

section BoolCubeEquivFin

/-- Canonical equivalence between the $d$-dimensional Boolean hypercube
$\mathrm{Fin}\,d \to \mathrm{Bool}$ and $\mathrm{Fin}(2^d)$, constructed recursively by binary
expansion across coordinates using `finTwoEquiv.symm`. -/
noncomputable def boolCubeEquivFin : (d : ℕ) → (Fin d → Bool) ≃ Fin (2 ^ d)
  | 0 =>
    { toFun := fun _ ↦ ⟨0, Nat.zero_lt_one⟩
      invFun := fun _ i ↦ i.elim0
      left_inv := fun _ ↦ funext fun i ↦ i.elim0
      right_inv := fun ⟨v, hv⟩ ↦ by ext; exact (Nat.lt_one_iff.mp hv).symm }
  | d + 1 =>
    (Fin.consEquiv (fun _ : Fin (d + 1) ↦ Bool)).symm.trans
      ((Equiv.prodCongr finTwoEquiv.symm (boolCubeEquivFin d)).trans
        (finProdFinEquiv.trans (finCongr (@Nat.pow_succ' 2 d).symm)))

/-- Evaluating `BooleanFunction.boolCubeEquivFin` at $d = 0$ maps the unique empty tuple to
$0 \in \mathrm{Fin}\,1$. -/
lemma boolCubeEquivFin_zero_apply (x : Fin 0 → Bool) :
    boolCubeEquivFin 0 x = ⟨0, Nat.zero_lt_one⟩ :=
  rfl

/-- Evaluating the inverse of `BooleanFunction.boolCubeEquivFin` at $d = 0$ eliminates on
$\mathrm{Fin}\,0$. -/
lemma boolCubeEquivFin_zero_symm_apply (k : Fin (2 ^ 0)) (i : Fin 0) :
    (boolCubeEquivFin 0).symm k i = i.elim0 :=
  rfl

/-- Recursive forward evaluation of `BooleanFunction.boolCubeEquivFin` at dimension $d + 1$. -/
@[simp, grind =]
lemma boolCubeEquivFin_succ_apply (d : ℕ) (x : Fin (d + 1) → Bool) :
    boolCubeEquivFin (d + 1) x =
      finCongr (@Nat.pow_succ' 2 d).symm
        (finProdFinEquiv (finTwoEquiv.symm (x 0), boolCubeEquivFin d (Fin.tail x))) :=
  rfl

/-- Recursive inverse evaluation of `BooleanFunction.boolCubeEquivFin` at dimension $d + 1$. -/
@[simp, grind =]
lemma boolCubeEquivFin_succ_symm_apply (d : ℕ) (k : Fin (2 ^ (d + 1))) :
    (boolCubeEquivFin (d + 1)).symm k =
      Fin.cons (finTwoEquiv (finProdFinEquiv.symm (finCongr (@Nat.pow_succ' 2 d) k)).1)
        ((boolCubeEquivFin d).symm
          (finProdFinEquiv.symm (finCongr (@Nat.pow_succ' 2 d) k)).2) :=
  rfl

/-- The cardinality of the $d$-dimensional Boolean hypercube $\mathrm{Fin}\,d \to \mathrm{Bool}$
equals $2^d$. -/
lemma card_boolCube (d : ℕ) : Fintype.card (Fin d → Bool) = 2 ^ d := by
  rw [Fintype.card_congr (boolCubeEquivFin d), Fintype.card_fin]

end BoolCubeEquivFin

/-! ### Hypercube Disjunction and Global Parity -/

section DisjunctionAndParity

variable {ι : Type*} [Fintype ι]

/-- The Boolean disjunction $\mathrm{OR}_\iota : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$ on a
finite index type $\iota$, returning `true` if and only if $z_i = \mathrm{true}$ for at least one
coordinate $i \in \iota$. -/
def orBool (z : ι → Bool) : Bool :=
  decide (∃ i : ι, z i = true)

/-- Definitional unfolding of `BooleanFunction.orBool`. -/
lemma orBool_def (z : ι → Bool) :
    orBool z = decide (∃ i : ι, z i = true) :=
  rfl

/-- `BooleanFunction.orBool` evaluates to `true` at $z$ if and only if $z_i = \mathrm{true}$ for
some coordinate $i \in \iota$. -/
@[simp, grind =]
lemma orBool_eq_true_iff {z : ι → Bool} :
    orBool z = true ↔ ∃ i : ι, z i = true :=
  decide_eq_true_iff

/-- `BooleanFunction.orBool` evaluates to `false` at $z$ if and only if $z_i = \mathrm{false}$ for
every coordinate $i \in \iota$. -/
@[simp, grind =]
lemma orBool_eq_false_iff {z : ι → Bool} :
    orBool z = false ↔ ∀ i : ι, z i = false := by
  simp [orBool]

/-- `BooleanFunction.orBool` evaluates to `false` on the all-`false` configuration. -/
@[simp, grind =]
lemma orBool_false :
    orBool (fun _ : ι ↦ false) = false := by
  simp [orBool]

/-- If $z_i = \mathrm{true}$ at some coordinate $i \in \iota$, then `BooleanFunction.orBool` at $z$
evaluates to `true`. -/
lemma orBool_eq_true_of_eq_true {z : ι → Bool} {i : ι} (hi : z i = true) :
    orBool z = true :=
  orBool_eq_true_iff.mpr ⟨i, hi⟩

/-- `BooleanFunction.orBool` evaluates to `true` at $z$ if and only if its finite support
`BooleanFunction.boolSupport` is nonempty. -/
lemma orBool_eq_true_iff_boolSupport_nonempty {z : ι → Bool} :
    orBool z = true ↔ (boolSupport z).Nonempty := by
  simp [Finset.Nonempty]

/-- The global Boolean parity function $p_\iota : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$ on a
finite index type $\iota$, returning `true` if and only if the Hamming weight
$|S(z)| = |\mathrm{boolSupport}(z)|$ is odd. -/
def parity (z : ι → Bool) : Bool :=
  decide ((boolSupport z).card % 2 = 1)

/-- Definitional unfolding of `BooleanFunction.parity`. -/
lemma parity_def (z : ι → Bool) :
    parity z = decide ((boolSupport z).card % 2 = 1) :=
  rfl

/-- `BooleanFunction.parity` evaluates to `false` on the all-`false` configuration. -/
@[simp]
lemma parity_false :
    parity (fun _ : ι ↦ false) = false := by
  simp [parity]

end DisjunctionAndParity

/-! ### Single-Coordinate Flips and Hypercube Bridges -/

section CoordinateFlip

variable {ι : Type*} [DecidableEq ι]

/-- Single-coordinate negation $z^{\oplus i}$ on $\iota \to \mathrm{Bool}$, flipping the $i$-th
coordinate of $z$ while leaving all other coordinates unchanged. -/
def flipCoord (i : ι) (z : ι → Bool) : ι → Bool :=
  Function.update z i (!z i)

/-- Definitional unfolding of `BooleanFunction.flipCoord` via `Function.update`. -/
lemma flipCoord_def (i : ι) (z : ι → Bool) :
    flipCoord i z = Function.update z i (!z i) :=
  rfl

/-- Coordinatewise evaluation of `BooleanFunction.flipCoord` at any index $j \in \iota$. -/
lemma flipCoord_apply (i : ι) (z : ι → Bool) (j : ι) :
    flipCoord i z j = if j = i then !z i else z j := by
  simp [flipCoord, Function.update_apply]

/-- Evaluating `BooleanFunction.flipCoord` at the flipped coordinate $i$ negates $z_i$. -/
@[simp, grind =]
lemma flipCoord_same (i : ι) (z : ι → Bool) :
    flipCoord i z i = !z i := by
  simp [flipCoord]

/-- Evaluating `BooleanFunction.flipCoord` at any coordinate $j \ne i$ leaves $z_j$ unchanged. -/
lemma flipCoord_of_ne {i j : ι} (z : ι → Bool) (h : j ≠ i) :
    flipCoord i z j = z j := by
  simp [flipCoord, h]

/-- Coordinate negation `BooleanFunction.flipCoord` at $i$ is an involution on
$\iota \to \mathrm{Bool}$: $(z^{\oplus i})^{\oplus i} = z$. -/
@[simp, grind =]
lemma flipCoord_flipCoord (i : ι) (z : ι → Bool) :
    flipCoord i (flipCoord i z) = z := by
  ext j
  by_cases h : j = i
  · subst h
    simp
  · simp [flipCoord_of_ne _ h]

/-- Self-inverse equivalence on $\iota \to \mathrm{Bool}$ given by flipping coordinate $i$. -/
def flipCoordEquiv (i : ι) : (ι → Bool) ≃ (ι → Bool) where
  toFun := flipCoord i
  invFun := flipCoord i
  left_inv := flipCoord_flipCoord i
  right_inv := flipCoord_flipCoord i

/-- Definitional unfolding of `BooleanFunction.flipCoordEquiv`. -/
lemma flipCoordEquiv_def (i : ι) :
    flipCoordEquiv i =
      ⟨flipCoord i, flipCoord i, flipCoord_flipCoord i, flipCoord_flipCoord i⟩ :=
  rfl

/-- Applying `BooleanFunction.flipCoordEquiv` at $z$ evaluates `BooleanFunction.flipCoord`. -/
@[simp, grind =]
lemma flipCoordEquiv_apply (i : ι) (z : ι → Bool) :
    flipCoordEquiv i z = flipCoord i z :=
  rfl

/-- Applying the inverse of `BooleanFunction.flipCoordEquiv` at $z$ evaluates
`BooleanFunction.flipCoord`. -/
@[simp, grind =]
lemma flipCoordEquiv_symm_apply (i : ι) (z : ι → Bool) :
    (flipCoordEquiv i).symm z = flipCoord i z :=
  rfl

end CoordinateFlip

section CoordinateFlipFin

variable {n : ℕ}

/-- On `CommunicationComplexity.Hypercube`, `BooleanFunction.flipCoord` is definitionally equal to
`CommunicationComplexity.flipCoord`. -/
lemma flipCoord_fin (i : Fin n) (z : CommunicationComplexity.Hypercube n) :
    flipCoord i z = CommunicationComplexity.flipCoord i z :=
  rfl

/-- On `CommunicationComplexity.Hypercube`, `BooleanFunction.flipCoordEquiv` is definitionally equal
to `CommunicationComplexity.flipCoordEquiv`. -/
lemma flipCoordEquiv_fin (i : Fin n) :
    flipCoordEquiv i = CommunicationComplexity.flipCoordEquiv i :=
  rfl

end CoordinateFlipFin

/-! ### Pointwise and Global Boolean Sensitivity and Extremal Witnesses -/

section Sensitivity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : Type*} [DecidableEq α]

/-- The finite set of coordinates $S(f, z) := \{i \in \iota \mid f(z) \ne f(z^{\oplus i})\}$ at
which $f : (\iota \to \mathrm{Bool}) \to \alpha$ is sensitive at input
$z : \iota \to \mathrm{Bool}$. -/
def sensitiveCoords (f : (ι → Bool) → α) (z : ι → Bool) : Finset ι :=
  Finset.univ.filter (fun i ↦ f z ≠ f (flipCoord i z))

/-- Definitional unfolding of `BooleanFunction.sensitiveCoords`. -/
lemma sensitiveCoords_def (f : (ι → Bool) → α) (z : ι → Bool) :
    sensitiveCoords f z = Finset.univ.filter (fun i ↦ f z ≠ f (flipCoord i z)) :=
  rfl

/-- The finite set of coordinates $I(f, z) := \{i \in \iota \mid f(z) = f(z^{\oplus i})\}$ at
which $f : (\iota \to \mathrm{Bool}) \to \alpha$ is insensitive at input
$z : \iota \to \mathrm{Bool}$. -/
def insensitiveCoords (f : (ι → Bool) → α) (z : ι → Bool) : Finset ι :=
  Finset.univ.filter (fun i ↦ f z = f (flipCoord i z))

/-- Definitional unfolding of `BooleanFunction.insensitiveCoords`. -/
lemma insensitiveCoords_def (f : (ι → Bool) → α) (z : ι → Bool) :
    insensitiveCoords f z = Finset.univ.filter (fun i ↦ f z = f (flipCoord i z)) :=
  rfl

/-- The pointwise sensitivity $s(f, z) := |S(f, z)|$ of a function
$f : (\iota \to \mathrm{Bool}) \to \alpha$ at input $z : \iota \to \mathrm{Bool}$. -/
def pointwiseSensitivity (f : (ι → Bool) → α) (z : ι → Bool) : ℕ :=
  (sensitiveCoords f z).card

/-- Definitional unfolding of `BooleanFunction.pointwiseSensitivity` as the cardinality of
`BooleanFunction.sensitiveCoords`. -/
lemma pointwiseSensitivity_def (f : (ι → Bool) → α) (z : ι → Bool) :
    pointwiseSensitivity f z = (sensitiveCoords f z).card :=
  rfl

/-- The global Boolean sensitivity $s(f) := \max_{z \in \Omega_\iota} s(f, z)$ of a function
$f : (\iota \to \mathrm{Bool}) \to \alpha$ on the finite Boolean hypercube. -/
def booleanSensitivity (f : (ι → Bool) → α) : ℕ :=
  Finset.univ.sup (pointwiseSensitivity f)

/-- Definitional unfolding of `BooleanFunction.booleanSensitivity` as the supremum of
`BooleanFunction.pointwiseSensitivity` over `Finset.univ`. -/
lemma booleanSensitivity_def (f : (ι → Bool) → α) :
    booleanSensitivity f = Finset.univ.sup (pointwiseSensitivity f) :=
  rfl

/-- A coordinate $i \in \iota$ belongs to `BooleanFunction.sensitiveCoords` of $f$ at $z$ if and
only if flipping coordinate $i$ changes the value of $f$ at $z$. -/
@[simp, grind =]
lemma mem_sensitiveCoords_iff {f : (ι → Bool) → α} {z : ι → Bool} {i : ι} :
    i ∈ sensitiveCoords f z ↔ f z ≠ f (flipCoord i z) := by
  simp [sensitiveCoords]

/-- A coordinate $i \in \iota$ belongs to `BooleanFunction.insensitiveCoords` of $f$ at $z$ if and
only if flipping coordinate $i$ preserves the value of $f$ at $z$. -/
@[simp, grind =]
lemma mem_insensitiveCoords_iff {f : (ι → Bool) → α} {z : ι → Bool} {i : ι} :
    i ∈ insensitiveCoords f z ↔ f z = f (flipCoord i z) := by
  simp [insensitiveCoords]

/-- At every input $z : \iota \to \mathrm{Bool}$, the coordinate sets
`BooleanFunction.sensitiveCoords` and `BooleanFunction.insensitiveCoords` of $f$ are disjoint. -/
lemma disjoint_sensitiveCoords_insensitiveCoords (f : (ι → Bool) → α) (z : ι → Bool) :
    Disjoint (sensitiveCoords f z) (insensitiveCoords f z) := by
  rw [Finset.disjoint_left]
  intro i hsens hinsens
  exact (mem_sensitiveCoords_iff.mp hsens) (mem_insensitiveCoords_iff.mp hinsens)

/-- At every input $z : \iota \to \mathrm{Bool}$, the union of `BooleanFunction.sensitiveCoords` and
`BooleanFunction.insensitiveCoords` of $f$ is `Finset.univ`. -/
@[simp]
lemma sensitiveCoords_union_insensitiveCoords (f : (ι → Bool) → α) (z : ι → Bool) :
    sensitiveCoords f z ∪ insensitiveCoords f z = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_sensitiveCoords_iff, mem_insensitiveCoords_iff,
    Finset.mem_univ, iff_true]
  exact ne_or_eq (f z) (f (flipCoord i z))

/-- Partition identity for pointwise sensitivity: $s(f, z) + |I(f, z)| = |\iota|$. -/
lemma pointwiseSensitivity_add_card_insensitiveCoords (f : (ι → Bool) → α) (z : ι → Bool) :
    pointwiseSensitivity f z + (insensitiveCoords f z).card = Fintype.card ι := by
  rw [pointwiseSensitivity_def, ← Finset.card_union_of_disjoint
    (disjoint_sensitiveCoords_insensitiveCoords f z),
    sensitiveCoords_union_insensitiveCoords, Finset.card_univ]

/-- Pointwise sensitivity expressed as the complement of the number of insensitive coordinates:
$s(f, z) = |\iota| - |I(f, z)|$. -/
lemma pointwiseSensitivity_eq_sub_card_insensitiveCoords (f : (ι → Bool) → α) (z : ι → Bool) :
    pointwiseSensitivity f z = Fintype.card ι - (insensitiveCoords f z).card := by
  have h := pointwiseSensitivity_add_card_insensitiveCoords f z
  omega

/-- At every input $z : \iota \to \mathrm{Bool}$, the pointwise sensitivity $s(f, z)$ is bounded
above by the global Boolean sensitivity $s(f)$. -/
lemma pointwiseSensitivity_le_booleanSensitivity (f : (ι → Bool) → α) (z : ι → Bool) :
    pointwiseSensitivity f z ≤ booleanSensitivity f :=
  Finset.le_sup (f := pointwiseSensitivity f) (Finset.mem_univ z)

/-- At every input $z : \iota \to \mathrm{Bool}$, the pointwise sensitivity $s(f, z)$ is at most
the dimension $|\iota|$. -/
lemma pointwiseSensitivity_le (f : (ι → Bool) → α) (z : ι → Bool) :
    pointwiseSensitivity f z ≤ Fintype.card ι := by
  have h := pointwiseSensitivity_add_card_insensitiveCoords f z
  omega

/-- The global Boolean sensitivity $s(f)$ of any function
$f : (\iota \to \mathrm{Bool}) \to \alpha$ is at most $|\iota|$. -/
theorem booleanSensitivity_le (f : (ι → Bool) → α) :
    booleanSensitivity f ≤ Fintype.card ι := by
  rw [booleanSensitivity_def]
  exact Finset.sup_le fun z _ ↦ pointwiseSensitivity_le f z

/-- There exists a configuration $z : \iota \to \mathrm{Bool}$ at which the pointwise sensitivity
attains the global Boolean sensitivity: $s(f, z) = s(f)$. -/
theorem exists_pointwiseSensitivity_eq_booleanSensitivity (f : (ι → Bool) → α) :
    ∃ z : ι → Bool, pointwiseSensitivity f z = booleanSensitivity f := by
  obtain ⟨z, -, hz⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (pointwiseSensitivity f)
  exact ⟨z, hz.symm⟩

/-- The pointwise sensitivity of a constant function on $\iota \to \mathrm{Bool}$ is $0$ at every
input. -/
@[simp]
lemma pointwiseSensitivity_const (c : α) (z : ι → Bool) :
    pointwiseSensitivity (fun _ : ι → Bool ↦ c) z = 0 := by
  simp [pointwiseSensitivity, sensitiveCoords]

/-- The global Boolean sensitivity of a constant function on $\iota \to \mathrm{Bool}$ is $0$. -/
@[simp]
lemma booleanSensitivity_const (c : α) :
    booleanSensitivity (fun _ : ι → Bool ↦ c) = 0 :=
  Nat.eq_zero_of_le_zero (Finset.sup_le fun z _ ↦ (pointwiseSensitivity_const c z).le)

end Sensitivity

section ParityAndOrWitnesses

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma mem_boolSupport_flipCoord_iff (i j : ι) (z : ι → Bool) :
    j ∈ boolSupport (flipCoord i z) ↔
      (if j = i then z i = false else j ∈ boolSupport z) := by
  by_cases hij : j = i
  · subst hij
    cases hzi : z j <;> simp [flipCoord, hzi]
  · simp [hij, flipCoord_of_ne z hij]

/-- Flipping any coordinate $i \in \iota$ negates `BooleanFunction.parity`:
$p_\iota(z^{\oplus i}) = \overline{p_\iota(z)}$. -/
@[simp, grind =]
lemma parity_flipCoord (i : ι) (z : ι → Bool) :
    parity (flipCoord i z) = !parity z := by
  simp only [parity, ← decide_not, decide_eq_decide]
  by_cases hi : z i = true
  · have h_eq : boolSupport (flipCoord i z) = (boolSupport z).erase i := by
      ext j
      rw [mem_boolSupport_flipCoord_iff, Finset.mem_erase]
      by_cases hij : j = i <;> simp [hij, hi]
    have hmem : i ∈ boolSupport z := by simp [hi]
    have hcard := Finset.card_erase_add_one hmem
    rw [h_eq]
    omega
  · have hi' : z i = false := Bool.eq_false_iff.mpr hi
    have h_eq : boolSupport (flipCoord i z) = insert i (boolSupport z) := by
      ext j
      rw [mem_boolSupport_flipCoord_iff, Finset.mem_insert]
      by_cases hij : j = i <;> simp [hij, hi']
    have hnotmem : i ∉ boolSupport z := by simp [hi']
    have hcard := Finset.card_insert_of_notMem hnotmem
    rw [h_eq, hcard]
    omega

/-- At every input $z : \iota \to \mathrm{Bool}$, the global parity function
`BooleanFunction.parity` has pointwise sensitivity equal to the dimension $|\iota|$. -/
@[simp, grind =]
theorem pointwiseSensitivity_parity (z : ι → Bool) :
    pointwiseSensitivity (parity (ι := ι)) z = Fintype.card ι := by
  have h_sens : sensitiveCoords (parity (ι := ι)) z = Finset.univ := by
    ext i
    simp [parity_flipCoord]
  rw [pointwiseSensitivity_def, h_sens, Finset.card_univ]

/-- The global Boolean sensitivity of `BooleanFunction.parity` on $\iota \to \mathrm{Bool}$ equals
the dimension $|\iota|$. -/
@[simp, grind =]
theorem booleanSensitivity_parity :
    booleanSensitivity (parity (ι := ι)) = Fintype.card ι := by
  obtain ⟨z, hz⟩ := exists_pointwiseSensitivity_eq_booleanSensitivity (parity (ι := ι))
  rw [← hz, pointwiseSensitivity_parity]

/-- At the all-`false` configuration, the Boolean disjunction `BooleanFunction.orBool` has
pointwise sensitivity equal to the dimension $|\iota|$. -/
@[simp]
lemma pointwiseSensitivity_orBool_false :
    pointwiseSensitivity (orBool (ι := ι)) (fun _ ↦ false) = Fintype.card ι := by
  have h_sens : sensitiveCoords (orBool (ι := ι)) (fun _ ↦ false) = Finset.univ := by
    ext i
    simp only [mem_sensitiveCoords_iff, orBool_false, Finset.mem_univ, iff_true]
    have h_true : orBool (flipCoord i (fun _ : ι ↦ false)) = true :=
      orBool_eq_true_of_eq_true (i := i) (by simp)
    rw [h_true]
    decide
  rw [pointwiseSensitivity_def, h_sens, Finset.card_univ]

/-- The global Boolean sensitivity of the Boolean disjunction `BooleanFunction.orBool` on
$\iota \to \mathrm{Bool}$ equals the dimension $|\iota|$. -/
@[simp]
lemma booleanSensitivity_orBool :
    booleanSensitivity (orBool (ι := ι)) = Fintype.card ι := by
  refine le_antisymm (booleanSensitivity_le (orBool (ι := ι))) ?_
  have h := pointwiseSensitivity_le_booleanSensitivity (orBool (ι := ι)) (fun _ ↦ false)
  rwa [pointwiseSensitivity_orBool_false] at h

/-- Non-vacuity witness on the nontrivial hypercube $\mathrm{Fin}\,2 \to \mathrm{Bool}$: there
exists a Boolean function attaining maximum sensitivity $2$. -/
lemma exists_booleanSensitivity_eq_two :
    ∃ f : (Fin 2 → Bool) → Bool, booleanSensitivity f = 2 :=
  ⟨parity, by simp⟩

/-- Negative/separation witness on the nontrivial hypercube $\mathrm{Fin}\,2 \to \mathrm{Bool}$:
there exists a Boolean function with sensitivity $0 \ne 2$. -/
lemma exists_booleanSensitivity_eq_zero :
    ∃ f : (Fin 2 → Bool) → Bool, booleanSensitivity f = 0 :=
  ⟨fun _ ↦ false, booleanSensitivity_const false⟩

end ParityAndOrWitnesses

end BooleanFunction
