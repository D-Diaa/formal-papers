module

public import PaperLib.AlgebraicTopology.Homotopy.PostnikovTower.Defs
public import TauCeti.AlgebraicTopology.EilenbergMacLane.Degree

/-!
# Graded Eilenberg–Mac Lane Group Families, Loop Delooping, Uniqueness, and Products

This module develops the structural theory of graded Eilenberg–Mac Lane $K(G, n)$ group families
and bridges them to topological Eilenberg–Mac Lane spaces (`TauCeti.IsEilenbergMacLaneSpace`):
1. Canonical model degree-$n$ equivalence formulas, loop delooping shifts
   (`IsEilenbergMacLaneGraded.loopShift`, `IsEilenbergMacLaneGraded.iterLoopShift`), and
   over-delooping vanishing (`IsEilenbergMacLaneGraded.subsingleton_loopShift_of_lt`).
2. Canonical degreewise uniqueness up to additive group isomorphism
   (`IsEilenbergMacLaneGraded.gradedAddEquiv`), uniqueness of graded homomorphisms intertwining the
   degree-$n$ inclusions (`IsEilenbergMacLaneGraded.eq_gradedAddEquiv_of_comp_iota`), groupoid
   coherence (`IsEilenbergMacLaneGraded.gradedAddEquiv_refl`,
   `IsEilenbergMacLaneGraded.gradedAddEquiv_symm`,
   `IsEilenbergMacLaneGraded.gradedAddEquiv_trans`), compatibility with loop shifts, graded
   bijectivity (`IsEilenbergMacLaneGraded.isGradedBijective_gradedAddEquiv`), and transfers across
   graded bijective homomorphism families and coefficient group isomorphisms
   (`IsEilenbergMacLaneGraded.ofGradedBijective`, `IsEilenbergMacLaneGraded.ofAddEquiv`).
3. Closure of graded Eilenberg–Mac Lane $K(-, n)$ group families under binary products
   (`IsEilenbergMacLaneGraded.prod`) and arbitrary indexed products (`IsEilenbergMacLaneGraded.pi`
   via `AddMonoidHom.piMap`), with canonical compatibility isomorphisms via `AddEquiv.prodCongr`
   and `AddEquiv.piCongrRight`.
4. Topological realization
   (`isEilenbergMacLaneGraded_reducedAbelianizedHomotopyGroup_of_isEilenbergMacLaneSpace`,
   `reducedAbelianizedHomotopyGroupEilenbergMacLaneEquiv`,
   `IsEilenbergMacLaneSpace.exists_isEilenbergMacLaneGraded`) showing that every pointed
   topological Eilenberg–Mac Lane space of type $K(G, m + 2)$ (`TauCeti.IsEilenbergMacLaneSpace`)
   canonically equips `ReducedAbelianizedHomotopyGroup` with a graded $K(G, m + 2)$ structure.
5. Concrete nontrivial integer model witnesses on $\mathbb{Z}$, $\mathbb{Z} \times \mathbb{Z}$, and
   $\{0, 1\} \to \mathbb{Z}$ (indexed by `Fin`), together with universal non-tautology theorems
   refuting constant nontrivial graded families (`not_isEilenbergMacLaneGraded_const`) and zero
   structure maps (`not_isEilenbergMacLaneGraded_zero`).

## Main declarations

- `PaperLib.AlgebraicTopology.IsEilenbergMacLaneGraded.loopShift`,
  `PaperLib.AlgebraicTopology.IsEilenbergMacLaneGraded.iterLoopShift`: loop-shifting a graded
  $K(G, n + 1)$ group family (or $d$-fold loop-shifting a graded $K(G, n + d)$ group family) yields
  a graded $K(G, n)$ group family.
- `PaperLib.AlgebraicTopology.IsEilenbergMacLaneGraded.subsingleton_loopShift_of_lt`: over-delooping
  vanishing ($(\Omega^d\pi)_k$ via `iterLoopShift` is a `Subsingleton` in all degrees
  $k \in \mathbb{N}$ whenever $n < d$).
- `PaperLib.AlgebraicTopology.IsEilenbergMacLaneGraded.gradedAddEquiv`: canonical degreewise
  additive group isomorphism $\pi_k \simeq \pi'_k$ ($k \in \mathbb{N}$) between any two graded
  $K(G, n)$ group families, uniquely characterized among graded homomorphisms intertwining $\iota$
  and $\iota'$ by
  `PaperLib.AlgebraicTopology.IsEilenbergMacLaneGraded.eq_gradedAddEquiv_of_comp_iota`.
- `PaperLib.AlgebraicTopology.IsEilenbergMacLaneGraded.isGradedBijective_gradedAddEquiv`,
  `PaperLib.AlgebraicTopology.IsEilenbergMacLaneGraded.ofGradedBijective`,
  `PaperLib.AlgebraicTopology.IsEilenbergMacLaneGraded.ofAddEquiv`: graded bijectivity of
  canonical comparisons and transfer of graded $K(G, n)$ structures along graded bijective
  homomorphism families and coefficient isomorphisms.
- `PaperLib.AlgebraicTopology.IsEilenbergMacLaneGraded.prod`,
  `PaperLib.AlgebraicTopology.IsEilenbergMacLaneGraded.pi`: binary and arbitrary indexed products
  of graded $K(-, n)$ group families using `AddMonoidHom.prodMap` and `AddMonoidHom.piMap`.
- `PaperLib.AlgebraicTopology.eilenbergMacLaneSpaceIota`,
  `PaperLib.AlgebraicTopology.eilenbergMacLaneSpaceRho`,
  `isEilenbergMacLaneGraded_reducedAbelianizedHomotopyGroup_of_isEilenbergMacLaneSpace`,
  `PaperLib.AlgebraicTopology.reducedAbelianizedHomotopyGroupEilenbergMacLaneEquiv`,
  `PaperLib.AlgebraicTopology.IsEilenbergMacLaneSpace.exists_isEilenbergMacLaneGraded`: canonical
  bridge from `TauCeti.IsEilenbergMacLaneSpace` in degree $m + 2$ to `IsEilenbergMacLaneGraded` on
  `ReducedAbelianizedHomotopyGroup`.
- `PaperLib.AlgebraicTopology.isEilenbergMacLaneGraded_int`,
  `PaperLib.AlgebraicTopology.isEilenbergMacLaneGraded_prod_int`,
  `PaperLib.AlgebraicTopology.isEilenbergMacLaneGraded_pi_finTwo_int`,
  `PaperLib.AlgebraicTopology.not_isEilenbergMacLaneGraded_const`,
  `PaperLib.AlgebraicTopology.not_isEilenbergMacLaneGraded_zero`: concrete `Nontrivial` witnesses
  and universal non-tautology theorems.
-/

public section

namespace PaperLib.AlgebraicTopology

section LoopDeloopingAndCanonicalModel

variable {G : Type*} [AddCommGroup G] {n : ℕ}

/-- Let $G$ be an additive commutative group and $n \in \mathbb{N}$. Evaluating the canonical
degree-$n$ additive group isomorphism (`IsEilenbergMacLaneGraded.degreeAddEquiv` of
`isEilenbergMacLaneGraded_eilenbergMacLaneModel`) on an element $g \in G$ equals $\iota(g)$
(`eilenbergMacLaneIota`). -/
@[grind =]
lemma eilenbergMacLaneModel_degreeAddEquiv_apply (g : G) :
    (isEilenbergMacLaneGraded_eilenbergMacLaneModel G n).degreeAddEquiv g =
      eilenbergMacLaneIota G n g :=
  rfl

/-- Let $G$ be an additive commutative group and $n \in \mathbb{N}$. Evaluating the inverse of the
canonical degree-$n$ additive group isomorphism (`IsEilenbergMacLaneGraded.degreeAddEquiv` of
`isEilenbergMacLaneGraded_eilenbergMacLaneModel`) on an element $x$ of `eilenbergMacLaneModel` in
degree $n$ equals $\rho(x)$ (`eilenbergMacLaneRho`). -/
@[grind =]
lemma eilenbergMacLaneModel_degreeAddEquiv_symm_apply (x : eilenbergMacLaneModel G n n) :
    (isEilenbergMacLaneGraded_eilenbergMacLaneModel G n).degreeAddEquiv.symm x =
      eilenbergMacLaneRho G n x :=
  rfl

/-- If $(\pi, \iota, \rho)$ is a graded Eilenberg–Mac Lane $K(G, n + 1)$ group family, then its
loop shift $(\Omega\pi, \iota, \rho)$ (`PaperLib.AlgebraicTopology.loopShift`) is a graded
Eilenberg–Mac Lane $K(G, n)$ group family. -/
theorem IsEilenbergMacLaneGraded.loopShift {π : ℕ → Type*} [∀ k, AddCommGroup (π k)]
    {ι : G →+ π (n + 1)} {ρ : π (n + 1) →+ G}
    (h : IsEilenbergMacLaneGraded G (n + 1) π ι ρ) :
    IsEilenbergMacLaneGraded G n (PaperLib.AlgebraicTopology.loopShift π) ι ρ := by
  refine ⟨⟨h.comp_iota, h.iota_comp⟩, fun k hk x ↦ ?_⟩
  exact h.eq_zero_of_ne (Nat.add_right_cancel_iff.not.mpr hk) x

/-- Loop-shifting a graded $K(G, n + 1)$ group family preserves its canonical degree-$n$ additive
group isomorphism with $G$. -/
@[grind =]
lemma IsEilenbergMacLaneGraded.loopShift_degreeAddEquiv {π : ℕ → Type*} [∀ k, AddCommGroup (π k)]
    {ι : G →+ π (n + 1)} {ρ : π (n + 1) →+ G}
    (h : IsEilenbergMacLaneGraded G (n + 1) π ι ρ) :
    h.loopShift.degreeAddEquiv = h.degreeAddEquiv :=
  rfl

/-- If $(\pi, \iota, \rho)$ is a graded Eilenberg–Mac Lane $K(G, n + d)$ group family, then its
$d$-fold loop shift $(\Omega^d\pi, \iota, \rho)$ (`PaperLib.AlgebraicTopology.iterLoopShift`) is a
graded Eilenberg–Mac Lane $K(G, n)$ group family. -/
theorem IsEilenbergMacLaneGraded.iterLoopShift {d : ℕ} {π : ℕ → Type*} [∀ k, AddCommGroup (π k)]
    {ι : G →+ π (n + d)} {ρ : π (n + d) →+ G}
    (h : IsEilenbergMacLaneGraded G (n + d) π ι ρ) :
    IsEilenbergMacLaneGraded G n (PaperLib.AlgebraicTopology.iterLoopShift d π) ι ρ := by
  refine ⟨⟨h.comp_iota, h.iota_comp⟩, fun k hk x ↦ ?_⟩
  exact h.eq_zero_of_ne (Nat.add_right_cancel_iff.not.mpr hk) x

/-- Iterated loop-shifting a graded $K(G, n + d)$ group family preserves its canonical degree-$n$
additive group isomorphism with $G$. -/
@[grind =]
lemma IsEilenbergMacLaneGraded.iterLoopShift_degreeAddEquiv {d : ℕ} {π : ℕ → Type*}
    [∀ k, AddCommGroup (π k)] {ι : G →+ π (n + d)} {ρ : π (n + d) →+ G}
    (h : IsEilenbergMacLaneGraded G (n + d) π ι ρ) :
    h.iterLoopShift.degreeAddEquiv = h.degreeAddEquiv :=
  rfl

variable (G n) in
/-- Loop-shifting the canonical graded $K(G, n + 1)$ model produces a graded $K(G, n)$ group
family. -/
theorem isEilenbergMacLaneGraded_loopShift_eilenbergMacLaneModel :
    IsEilenbergMacLaneGraded G n (loopShift (eilenbergMacLaneModel G (n + 1)))
      (eilenbergMacLaneIota G (n + 1)) (eilenbergMacLaneRho G (n + 1)) :=
  (isEilenbergMacLaneGraded_eilenbergMacLaneModel G (n + 1)).loopShift

variable (G n) in
/-- The $d$-fold loop shift of the canonical graded $K(G, n + d)$ model is a graded $K(G, n)$ group
family. -/
theorem isEilenbergMacLaneGraded_iterLoopShift_eilenbergMacLaneModel (d : ℕ) :
    IsEilenbergMacLaneGraded G n (iterLoopShift d (eilenbergMacLaneModel G (n + d)))
      (eilenbergMacLaneIota G (n + d)) (eilenbergMacLaneRho G (n + d)) :=
  (isEilenbergMacLaneGraded_eilenbergMacLaneModel G (n + d)).iterLoopShift

/-- Over-delooping elementwise vanishing: if $(\pi, \iota, \rho)$ is a graded Eilenberg–Mac Lane
$K(G, n)$ group family and $n < d$, then every element of $(\Omega^d\pi)_k$ is zero in every degree
$k \in \mathbb{N}$. -/
theorem IsEilenbergMacLaneGraded.eq_zero_iterLoopShift_of_lt {d : ℕ} {π : ℕ → Type*}
    [∀ k, AddCommGroup (π k)] {ι : G →+ π n} {ρ : π n →+ G}
    (h : IsEilenbergMacLaneGraded G n π ι ρ) (hd : n < d) (k : ℕ)
    (x : PaperLib.AlgebraicTopology.iterLoopShift d π k) :
    x = 0 := by
  have hne : k + d ≠ n := Nat.ne_of_gt (Nat.lt_of_lt_of_le hd (Nat.le_add_left d k))
  exact h.eq_zero_of_ne hne x

/-- Over-delooping vanishing: if $(\pi, \iota, \rho)$ is a graded Eilenberg–Mac Lane $K(G, n)$ group
family and $n < d$, then the $d$-fold loop-shifted group $(\Omega^d\pi)_k$ is a `Subsingleton` in
every degree $k \in \mathbb{N}$. -/
theorem IsEilenbergMacLaneGraded.subsingleton_loopShift_of_lt {d : ℕ} {π : ℕ → Type*}
    [∀ k, AddCommGroup (π k)] {ι : G →+ π n} {ρ : π n →+ G}
    (h : IsEilenbergMacLaneGraded G n π ι ρ) (hd : n < d) (k : ℕ) :
    Subsingleton (PaperLib.AlgebraicTopology.iterLoopShift d π k) :=
  ⟨fun x y ↦ by rw [h.eq_zero_iterLoopShift_of_lt hd k x, h.eq_zero_iterLoopShift_of_lt hd k y]⟩

/-- Looping a graded $K(G, 0)$ group family once yields a subsingleton group in every degree
$k \in \mathbb{N}$. -/
theorem IsEilenbergMacLaneGraded.subsingleton_loopShift_zero {π : ℕ → Type*}
    [∀ k, AddCommGroup (π k)] {ι : G →+ π 0} {ρ : π 0 →+ G}
    (h : IsEilenbergMacLaneGraded G 0 π ι ρ) (k : ℕ) :
    Subsingleton (PaperLib.AlgebraicTopology.loopShift π k) :=
  h.subsingleton_loopShift_of_lt Nat.zero_lt_one k

end LoopDeloopingAndCanonicalModel

section GradedUniquenessAndTransfer

variable {G : Type*} [AddCommGroup G] {n : ℕ}
  {π : ℕ → Type*} [∀ k, AddCommGroup (π k)] {ι : G →+ π n} {ρ : π n →+ G}
  {π' : ℕ → Type*} [∀ k, AddCommGroup (π' k)] {ι' : G →+ π' n} {ρ' : π' n →+ G}
  {π'' : ℕ → Type*} [∀ k, AddCommGroup (π'' k)] {ι'' : G →+ π'' n} {ρ'' : π'' n →+ G}

/-- Given two graded Eilenberg–Mac Lane $K(G, n)$ group families $(\pi, \iota, \rho)$ and
$(\pi', \iota', \rho')$, their canonical degreewise additive group isomorphism
$\pi_k \simeq \pi'_k$ in every degree $k \in \mathbb{N}$, equal to $\iota' \circ \rho$ in degree
$n$ and to the unique zero equivalence between subsingleton groups in degrees $k \ne n$. -/
@[expose]
def IsEilenbergMacLaneGraded.gradedAddEquiv (h : IsEilenbergMacLaneGraded G n π ι ρ)
    (h' : IsEilenbergMacLaneGraded G n π' ι' ρ') (k : ℕ) : π k ≃+ π' k :=
  if hk : k = n then
    hk ▸ h.degreeAddEquiv.symm.trans h'.degreeAddEquiv
  else
    { toFun := 0
      invFun := 0
      left_inv := fun x ↦ (h.eq_zero_of_ne hk x).symm
      right_inv := fun y ↦ (h'.eq_zero_of_ne hk y).symm
      map_add' := fun _ _ ↦ (add_zero 0).symm }

/-- Definitional unfolding of `IsEilenbergMacLaneGraded.gradedAddEquiv`. -/
lemma IsEilenbergMacLaneGraded.gradedAddEquiv_def (h : IsEilenbergMacLaneGraded G n π ι ρ)
    (h' : IsEilenbergMacLaneGraded G n π' ι' ρ') (k : ℕ) :
    h.gradedAddEquiv h' k =
      if hk : k = n then
        hk ▸ h.degreeAddEquiv.symm.trans h'.degreeAddEquiv
      else
        { toFun := 0
          invFun := 0
          left_inv := fun x ↦ (h.eq_zero_of_ne hk x).symm
          right_inv := fun y ↦ (h'.eq_zero_of_ne hk y).symm
          map_add' := fun _ _ ↦ (add_zero 0).symm } :=
  rfl

/-- The degree-$n$ canonical comparison isomorphism between two graded $K(G, n)$ group families is
the composite of their canonical degree-$n$ isomorphisms. -/
lemma IsEilenbergMacLaneGraded.gradedAddEquiv_self (h : IsEilenbergMacLaneGraded G n π ι ρ)
    (h' : IsEilenbergMacLaneGraded G n π' ι' ρ') :
    h.gradedAddEquiv h' n = h.degreeAddEquiv.symm.trans h'.degreeAddEquiv := by
  simp only [IsEilenbergMacLaneGraded.gradedAddEquiv_def, ↓reduceDIte]

/-- Evaluating the degree-$n$ comparison isomorphism on an element $x \in \pi_n$ yields
$\iota'(\rho(x))$. -/
@[simp, grind =]
lemma IsEilenbergMacLaneGraded.gradedAddEquiv_apply_self (h : IsEilenbergMacLaneGraded G n π ι ρ)
    (h' : IsEilenbergMacLaneGraded G n π' ι' ρ') (x : π n) :
    h.gradedAddEquiv h' n x = ι' (ρ x) := by
  rw [h.gradedAddEquiv_self h']
  rfl

/-- Evaluating the inverse of the degree-$n$ comparison isomorphism on $y \in \pi'_n$ yields
$\iota(\rho'(y))$. -/
@[simp, grind =]
lemma IsEilenbergMacLaneGraded.gradedAddEquiv_symm_apply_self
    (h : IsEilenbergMacLaneGraded G n π ι ρ)
    (h' : IsEilenbergMacLaneGraded G n π' ι' ρ') (y : π' n) :
    (h.gradedAddEquiv h' n).symm y = ι (ρ' y) := by
  rw [h.gradedAddEquiv_self h']
  rfl

/-- Outside degree $n$, the comparison isomorphism `IsEilenbergMacLaneGraded.gradedAddEquiv`
evaluates to zero. -/
@[grind =]
lemma IsEilenbergMacLaneGraded.gradedAddEquiv_eq_zero_of_ne
    (h : IsEilenbergMacLaneGraded G n π ι ρ)
    (h' : IsEilenbergMacLaneGraded G n π' ι' ρ') {k : ℕ} (hk : k ≠ n) (x : π k) :
    h.gradedAddEquiv h' k x = 0 :=
  h'.eq_zero_of_ne hk _

/-- Outside degree $n$, the inverse of `IsEilenbergMacLaneGraded.gradedAddEquiv` evaluates to
zero. -/
@[grind =]
lemma IsEilenbergMacLaneGraded.gradedAddEquiv_symm_eq_zero_of_ne
    (h : IsEilenbergMacLaneGraded G n π ι ρ)
    (h' : IsEilenbergMacLaneGraded G n π' ι' ρ') {k : ℕ} (hk : k ≠ n) (y : π' k) :
    (h.gradedAddEquiv h' k).symm y = 0 :=
  h.eq_zero_of_ne hk _

/-- The degree-$n$ comparison isomorphism (`IsEilenbergMacLaneGraded.gradedAddEquiv`) intertwines
the inclusion homomorphisms $\iota$ and $\iota'$. -/
@[grind =]
lemma IsEilenbergMacLaneGraded.gradedAddEquiv_iota (h : IsEilenbergMacLaneGraded G n π ι ρ)
    (h' : IsEilenbergMacLaneGraded G n π' ι' ρ') (g : G) :
    h.gradedAddEquiv h' n (ι g) = ι' g := by
  rw [h.gradedAddEquiv_apply_self h', h.rho_iota]

/-- The degree-$n$ comparison isomorphism (`IsEilenbergMacLaneGraded.gradedAddEquiv`) intertwines
the retraction homomorphisms $\rho$ and $\rho'$. -/
@[grind =]
lemma IsEilenbergMacLaneGraded.rho_gradedAddEquiv (h : IsEilenbergMacLaneGraded G n π ι ρ)
    (h' : IsEilenbergMacLaneGraded G n π' ι' ρ') (x : π n) :
    ρ' (h.gradedAddEquiv h' n x) = ρ x := by
  rw [h.gradedAddEquiv_apply_self h', h'.rho_iota]

/-- Uniqueness of the comparison morphism between two graded $K(G, n)$ group families: any graded
family of additive homomorphisms $(f_k : \pi_k \to \pi'_k)_{k \in \mathbb{N}}$ whose degree-$n$
component satisfies $f_n(\iota(g)) = \iota'(g)$ for all $g \in G$ coincides with
`IsEilenbergMacLaneGraded.gradedAddEquiv` in every degree $k \in \mathbb{N}$. -/
theorem IsEilenbergMacLaneGraded.eq_gradedAddEquiv_of_comp_iota
    (h : IsEilenbergMacLaneGraded G n π ι ρ)
    (h' : IsEilenbergMacLaneGraded G n π' ι' ρ') {f : ∀ k : ℕ, π k →+ π' k}
    (hf : ∀ g : G, f n (ι g) = ι' g) (k : ℕ) :
    f k = (h.gradedAddEquiv h' k).toAddMonoidHom := by
  by_cases hk : k = n
  · subst hk
    ext x
    calc
      f k x = f k (ι (ρ x)) := by rw [h.iota_rho]
      _ = ι' (ρ x) := hf (ρ x)
      _ = (h.gradedAddEquiv h' k).toAddMonoidHom x := by
        simp only [AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
          h.gradedAddEquiv_apply_self]
  · ext x
    rw [h'.eq_zero_of_ne hk (f k x), AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
      h.gradedAddEquiv_eq_zero_of_ne h' hk x]

/-- The canonical comparison isomorphism from a graded $K(G, n)$ group family to itself is the
identity additive equivalence in every degree $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem IsEilenbergMacLaneGraded.gradedAddEquiv_refl
    (h : IsEilenbergMacLaneGraded G n π ι ρ) (k : ℕ) :
    h.gradedAddEquiv h k = AddEquiv.refl (π k) := by
  by_cases hk : k = n
  · subst hk
    ext x
    simp only [h.gradedAddEquiv_apply_self, h.iota_rho, AddEquiv.refl_apply]
  · ext x
    rw [h.gradedAddEquiv_eq_zero_of_ne h hk, AddEquiv.refl_apply, h.eq_zero_of_ne hk x]

/-- Symmetry of the canonical comparison isomorphism between graded $K(G, n)$ group families. -/
@[grind =]
theorem IsEilenbergMacLaneGraded.gradedAddEquiv_symm (h : IsEilenbergMacLaneGraded G n π ι ρ)
    (h' : IsEilenbergMacLaneGraded G n π' ι' ρ') (k : ℕ) :
    (h.gradedAddEquiv h' k).symm = h'.gradedAddEquiv h k := by
  by_cases hk : k = n
  · subst hk
    ext y
    simp only [h.gradedAddEquiv_symm_apply_self, h'.gradedAddEquiv_apply_self]
  · ext y
    rw [h.gradedAddEquiv_symm_eq_zero_of_ne h' hk, h'.gradedAddEquiv_eq_zero_of_ne h hk]

/-- Transitivity (groupoid coherence) of the canonical comparison isomorphism across three graded
$K(G, n)$ group families. -/
@[simp, grind =]
theorem IsEilenbergMacLaneGraded.gradedAddEquiv_trans (h : IsEilenbergMacLaneGraded G n π ι ρ)
    (h' : IsEilenbergMacLaneGraded G n π' ι' ρ')
    (h'' : IsEilenbergMacLaneGraded G n π'' ι'' ρ'') (k : ℕ) :
    (h.gradedAddEquiv h' k).trans (h'.gradedAddEquiv h'' k) = h.gradedAddEquiv h'' k := by
  by_cases hk : k = n
  · subst hk
    ext x
    simp only [AddEquiv.trans_apply, h.gradedAddEquiv_apply_self, h'.gradedAddEquiv_apply_self,
      h'.rho_iota]
  · ext x
    simp only [AddEquiv.trans_apply, h'.gradedAddEquiv_eq_zero_of_ne h'' hk,
      h.gradedAddEquiv_eq_zero_of_ne h'' hk]

/-- Loop-shifting two graded $K(G, n + 1)$ group families shifts their canonical comparison
isomorphism by one degree. -/
@[grind =]
theorem IsEilenbergMacLaneGraded.loopShift_gradedAddEquiv
    {ι : G →+ π (n + 1)} {ρ : π (n + 1) →+ G}
    {ι' : G →+ π' (n + 1)} {ρ' : π' (n + 1) →+ G}
    (h : IsEilenbergMacLaneGraded G (n + 1) π ι ρ)
    (h' : IsEilenbergMacLaneGraded G (n + 1) π' ι' ρ') (k : ℕ) :
    h.loopShift.gradedAddEquiv h'.loopShift k = h.gradedAddEquiv h' (k + 1) := by
  by_cases hk : k = n
  · subst hk
    ext x
    simp only [IsEilenbergMacLaneGraded.gradedAddEquiv_apply_self]
  · have hk1 : k + 1 ≠ n + 1 := Nat.add_right_cancel_iff.not.mpr hk
    ext x
    rw [h.loopShift.gradedAddEquiv_eq_zero_of_ne h'.loopShift hk,
      h.gradedAddEquiv_eq_zero_of_ne h' hk1]

/-- Iterated loop-shifting two graded $K(G, n + d)$ group families shifts their canonical comparison
isomorphism by $d$ degrees. -/
@[grind =]
theorem IsEilenbergMacLaneGraded.iterLoopShift_gradedAddEquiv {d : ℕ}
    {ι : G →+ π (n + d)} {ρ : π (n + d) →+ G}
    {ι' : G →+ π' (n + d)} {ρ' : π' (n + d) →+ G}
    (h : IsEilenbergMacLaneGraded G (n + d) π ι ρ)
    (h' : IsEilenbergMacLaneGraded G (n + d) π' ι' ρ') (k : ℕ) :
    h.iterLoopShift.gradedAddEquiv h'.iterLoopShift k = h.gradedAddEquiv h' (k + d) := by
  by_cases hk : k = n
  · subst hk
    ext x
    simp only [IsEilenbergMacLaneGraded.gradedAddEquiv_apply_self]
  · have hkd : k + d ≠ n + d := Nat.add_right_cancel_iff.not.mpr hk
    ext x
    rw [h.iterLoopShift.gradedAddEquiv_eq_zero_of_ne h'.iterLoopShift hk,
      h.gradedAddEquiv_eq_zero_of_ne h' hkd]

/-- The degreewise additive homomorphisms induced by `IsEilenbergMacLaneGraded.gradedAddEquiv` are
graded bijective (`IsGradedBijective`) between any two graded $K(G, n)$ group families $\pi$ and
$\pi'$. -/
theorem IsEilenbergMacLaneGraded.isGradedBijective_gradedAddEquiv
    (h : IsEilenbergMacLaneGraded G n π ι ρ)
    (h' : IsEilenbergMacLaneGraded G n π' ι' ρ') :
    IsGradedBijective (fun k : ℕ ↦ (h.gradedAddEquiv h' k).toAddMonoidHom) :=
  fun k ↦ (h.gradedAddEquiv h' k).bijective

/-- Transferring a graded Eilenberg–Mac Lane $K(G, n)$ group structure across a graded bijective
family of additive homomorphisms $(f_k : \pi_k \to \pi'_k)_{k \in \mathbb{N}}$
(`IsGradedBijective`). -/
theorem IsEilenbergMacLaneGraded.ofGradedBijective (h : IsEilenbergMacLaneGraded G n π ι ρ)
    {f : ∀ k : ℕ, π k →+ π' k} (hf : IsGradedBijective f) :
    IsEilenbergMacLaneGraded G n π' ((f n).comp ι)
      (ρ.comp (hf.addEquiv n).symm.toAddMonoidHom) := by
  rw [isEilenbergMacLaneGraded_iff_forall]
  refine ⟨⟨fun g ↦ ?_, fun y ↦ ?_⟩, fun k hk y ↦ ?_⟩
  · simp only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
      hf.addEquiv_symm_apply_apply, h.rho_iota]
  · simp only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
      h.iota_rho, hf.apply_addEquiv_symm_apply]
  · obtain ⟨x, rfl⟩ := (hf k).surjective y
    rw [h.eq_zero_of_ne hk x, map_zero]

/-- The canonical degree-$n$ additive group isomorphism of a graded $K(G, n)$ group family
transferred along a graded bijective family (`IsGradedBijective`) is the composite
(`AddEquiv.trans`) of `IsEilenbergMacLaneGraded.degreeAddEquiv` with
`IsGradedBijective.addEquiv` in degree $n$. -/
@[simp, grind =]
lemma IsEilenbergMacLaneGraded.ofGradedBijective_degreeAddEquiv
    (h : IsEilenbergMacLaneGraded G n π ι ρ)
    {f : ∀ k : ℕ, π k →+ π' k} (hf : IsGradedBijective f) :
    (h.ofGradedBijective hf).degreeAddEquiv = h.degreeAddEquiv.trans (hf.addEquiv n) := by
  ext g
  rfl

/-- Transferring a graded Eilenberg–Mac Lane $K(G, n)$ group family along an additive group
isomorphism $e : G \simeq G'$ of the coefficient group. -/
theorem IsEilenbergMacLaneGraded.ofAddEquiv {G' : Type*} [AddCommGroup G']
    (h : IsEilenbergMacLaneGraded G n π ι ρ) (e : G ≃+ G') :
    IsEilenbergMacLaneGraded G' n π (ι.comp e.symm.toAddMonoidHom) (e.toAddMonoidHom.comp ρ) := by
  rw [isEilenbergMacLaneGraded_iff_forall]
  refine ⟨⟨fun g' ↦ ?_, fun x ↦ ?_⟩, fun k hk x ↦ h.eq_zero_of_ne hk x⟩
  · simp only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
      h.rho_iota, e.apply_symm_apply]
  · simp only [AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
      e.symm_apply_apply, h.iota_rho]

/-- The canonical degree-$n$ additive group isomorphism of a graded $K(G, n)$ group family
transferred along a coefficient isomorphism $e : G \simeq G'$ (`AddEquiv`) is the composite
(`AddEquiv.trans`) of $e^{-1}$ (`AddEquiv.symm`) with `IsEilenbergMacLaneGraded.degreeAddEquiv`. -/
@[simp, grind =]
lemma IsEilenbergMacLaneGraded.ofAddEquiv_degreeAddEquiv {G' : Type*} [AddCommGroup G']
    (h : IsEilenbergMacLaneGraded G n π ι ρ) (e : G ≃+ G') :
    (h.ofAddEquiv e).degreeAddEquiv = e.symm.trans h.degreeAddEquiv := by
  ext g'
  rfl

end GradedUniquenessAndTransfer

section GradedProducts

variable {n : ℕ}

/-- Given a graded Eilenberg–Mac Lane $K(G_1, n)$ group family $(\pi_1, \iota_1, \rho_1)$ and a
graded Eilenberg–Mac Lane $K(G_2, n)$ group family $(\pi_2, \iota_2, \rho_2)$ in the same degree
$n$, their degreewise product $k \mapsto \pi_1(k) \times \pi_2(k)$ equipped with the product
homomorphisms (`AddMonoidHom.prodMap`) of $(\iota_1, \iota_2)$ and $(\rho_1, \rho_2)$ is a graded
Eilenberg–Mac Lane $K(G_1 \times G_2, n)$ group family. -/
theorem IsEilenbergMacLaneGraded.prod {G₁ : Type*} {G₂ : Type*}
    [AddCommGroup G₁] [AddCommGroup G₂]
    {π₁ : ℕ → Type*} {π₂ : ℕ → Type*} [∀ k, AddCommGroup (π₁ k)] [∀ k, AddCommGroup (π₂ k)]
    {ι₁ : G₁ →+ π₁ n} {ρ₁ : π₁ n →+ G₁} {ι₂ : G₂ →+ π₂ n} {ρ₂ : π₂ n →+ G₂}
    (h₁ : IsEilenbergMacLaneGraded G₁ n π₁ ι₁ ρ₁)
    (h₂ : IsEilenbergMacLaneGraded G₂ n π₂ ι₂ ρ₂) :
    IsEilenbergMacLaneGraded (G₁ × G₂) n (fun k ↦ π₁ k × π₂ k)
      (AddMonoidHom.prodMap ι₁ ι₂) (AddMonoidHom.prodMap ρ₁ ρ₂) := by
  rw [isEilenbergMacLaneGraded_iff_forall]
  refine ⟨⟨fun ⟨g₁, g₂⟩ ↦ ?_, fun ⟨x₁, x₂⟩ ↦ ?_⟩, fun k hk ⟨x₁, x₂⟩ ↦ ?_⟩
  · exact Prod.ext (h₁.rho_iota g₁) (h₂.rho_iota g₂)
  · exact Prod.ext (h₁.iota_rho x₁) (h₂.iota_rho x₂)
  · exact Prod.ext (h₁.eq_zero_of_ne hk x₁) (h₂.eq_zero_of_ne hk x₂)

/-- The canonical degree-$n$ additive group isomorphism of a binary product graded $K(G_1 \times
G_2, n)$ group family (`IsEilenbergMacLaneGraded.prod`) is the product equivalence
(`AddEquiv.prodCongr`) of the factor isomorphisms `IsEilenbergMacLaneGraded.degreeAddEquiv`. -/
@[grind =]
lemma IsEilenbergMacLaneGraded.prod_degreeAddEquiv {G₁ : Type*} {G₂ : Type*}
    [AddCommGroup G₁] [AddCommGroup G₂] {π₁ : ℕ → Type*} {π₂ : ℕ → Type*}
    [∀ k, AddCommGroup (π₁ k)] [∀ k, AddCommGroup (π₂ k)]
    {ι₁ : G₁ →+ π₁ n} {ρ₁ : π₁ n →+ G₁} {ι₂ : G₂ →+ π₂ n} {ρ₂ : π₂ n →+ G₂}
    (h₁ : IsEilenbergMacLaneGraded G₁ n π₁ ι₁ ρ₁)
    (h₂ : IsEilenbergMacLaneGraded G₂ n π₂ ι₂ ρ₂) :
    (h₁.prod h₂).degreeAddEquiv = h₁.degreeAddEquiv.prodCongr h₂.degreeAddEquiv :=
  rfl

/-- Evaluating the canonical degree-$n$ additive group isomorphism of a binary product graded group
family on a pair $(g_1, g_2)$ yields $(\iota_1(g_1), \iota_2(g_2))$. -/
@[grind =]
lemma IsEilenbergMacLaneGraded.prod_degreeAddEquiv_apply {G₁ : Type*} {G₂ : Type*}
    [AddCommGroup G₁] [AddCommGroup G₂] {π₁ : ℕ → Type*} {π₂ : ℕ → Type*}
    [∀ k, AddCommGroup (π₁ k)] [∀ k, AddCommGroup (π₂ k)]
    {ι₁ : G₁ →+ π₁ n} {ρ₁ : π₁ n →+ G₁} {ι₂ : G₂ →+ π₂ n} {ρ₂ : π₂ n →+ G₂}
    (h₁ : IsEilenbergMacLaneGraded G₁ n π₁ ι₁ ρ₁)
    (h₂ : IsEilenbergMacLaneGraded G₂ n π₂ ι₂ ρ₂) (g : G₁ × G₂) :
    (h₁.prod h₂).degreeAddEquiv g = (ι₁ g.1, ι₂ g.2) :=
  rfl

/-- Evaluating the inverse of the canonical degree-$n$ additive group isomorphism of a binary
product graded group family on a pair $(x_1, x_2)$ yields $(\rho_1(x_1), \rho_2(x_2))$. -/
@[grind =]
lemma IsEilenbergMacLaneGraded.prod_degreeAddEquiv_symm_apply {G₁ : Type*} {G₂ : Type*}
    [AddCommGroup G₁] [AddCommGroup G₂] {π₁ : ℕ → Type*} {π₂ : ℕ → Type*}
    [∀ k, AddCommGroup (π₁ k)] [∀ k, AddCommGroup (π₂ k)]
    {ι₁ : G₁ →+ π₁ n} {ρ₁ : π₁ n →+ G₁} {ι₂ : G₂ →+ π₂ n} {ρ₂ : π₂ n →+ G₂}
    (h₁ : IsEilenbergMacLaneGraded G₁ n π₁ ι₁ ρ₁)
    (h₂ : IsEilenbergMacLaneGraded G₂ n π₂ ι₂ ρ₂) (x : π₁ n × π₂ n) :
    (h₁.prod h₂).degreeAddEquiv.symm x = (ρ₁ x.1, ρ₂ x.2) :=
  rfl

/-- The canonical degreewise comparison isomorphism between two binary product graded
$K(G_1 \times G_2, n)$ group families decomposes as the product `AddEquiv.prodCongr` of the factor
comparison isomorphisms in every degree $k \in \mathbb{N}$. -/
@[grind =]
theorem IsEilenbergMacLaneGraded.prod_gradedAddEquiv {G₁ : Type*} {G₂ : Type*}
    [AddCommGroup G₁] [AddCommGroup G₂]
    {π₁ : ℕ → Type*} {π₂ : ℕ → Type*} [∀ k, AddCommGroup (π₁ k)] [∀ k, AddCommGroup (π₂ k)]
    {π₁' : ℕ → Type*} {π₂' : ℕ → Type*}
    [∀ k, AddCommGroup (π₁' k)] [∀ k, AddCommGroup (π₂' k)]
    {ι₁ : G₁ →+ π₁ n} {ρ₁ : π₁ n →+ G₁} {ι₂ : G₂ →+ π₂ n} {ρ₂ : π₂ n →+ G₂}
    {ι₁' : G₁ →+ π₁' n} {ρ₁' : π₁' n →+ G₁} {ι₂' : G₂ →+ π₂' n} {ρ₂' : π₂' n →+ G₂}
    (h₁ : IsEilenbergMacLaneGraded G₁ n π₁ ι₁ ρ₁)
    (h₂ : IsEilenbergMacLaneGraded G₂ n π₂ ι₂ ρ₂)
    (h₁' : IsEilenbergMacLaneGraded G₁ n π₁' ι₁' ρ₁')
    (h₂' : IsEilenbergMacLaneGraded G₂ n π₂' ι₂' ρ₂') (k : ℕ) :
    (h₁.prod h₂).gradedAddEquiv (h₁'.prod h₂') k =
      (h₁.gradedAddEquiv h₁' k).prodCongr (h₂.gradedAddEquiv h₂' k) := by
  by_cases hk : k = n
  · subst hk
    apply AddEquiv.ext
    rintro ⟨x₁, x₂⟩
    rw [IsEilenbergMacLaneGraded.gradedAddEquiv_apply_self]
    exact Prod.ext (h₁.gradedAddEquiv_apply_self h₁' x₁).symm
      (h₂.gradedAddEquiv_apply_self h₂' x₂).symm
  · apply AddEquiv.ext
    rintro ⟨x₁, x₂⟩
    exact ((h₁'.prod h₂').eq_zero_of_ne hk _).trans
      ((h₁'.prod h₂').eq_zero_of_ne hk _).symm

/-- Given an arbitrary index type $I$ and a family of graded Eilenberg–Mac Lane $K(G_i, n)$ group
families $(\pi_i, \iota_i, \rho_i)_{i \in I}$ in the same degree $n$, their degreewise indexed
product $k \mapsto \prod_{i \in I} \pi_i(k)$ equipped with the coordinatewise homomorphisms
(`AddMonoidHom.piMap`) of $\iota$ and $\rho$ is a graded Eilenberg–Mac Lane
$K(\prod_{i \in I} G_i, n)$ group family. -/
theorem IsEilenbergMacLaneGraded.pi {I : Type*} {G : I → Type*} [∀ i, AddCommGroup (G i)]
    {π : I → ℕ → Type*} [∀ i k, AddCommGroup (π i k)]
    {ι : ∀ i, G i →+ π i n} {ρ : ∀ i, π i n →+ G i}
    (h : ∀ i, IsEilenbergMacLaneGraded (G i) n (π i) (ι i) (ρ i)) :
    IsEilenbergMacLaneGraded (∀ i, G i) n (fun k ↦ ∀ i, π i k)
      (AddMonoidHom.piMap ι) (AddMonoidHom.piMap ρ) := by
  rw [isEilenbergMacLaneGraded_iff_forall]
  refine ⟨⟨fun g ↦ funext fun i ↦ (h i).rho_iota (g i),
    fun x ↦ funext fun i ↦ (h i).iota_rho (x i)⟩,
    fun k hk x ↦ funext fun i ↦ (h i).eq_zero_of_ne hk (x i)⟩

/-- The canonical degree-$n$ additive group isomorphism of an indexed product graded group family
(`IsEilenbergMacLaneGraded.pi`) is the coordinatewise equivalence (`AddEquiv.piCongrRight`) of the
factor isomorphisms `IsEilenbergMacLaneGraded.degreeAddEquiv`. -/
@[grind =]
lemma IsEilenbergMacLaneGraded.pi_degreeAddEquiv {I : Type*} {G : I → Type*}
    [∀ i, AddCommGroup (G i)] {π : I → ℕ → Type*} [∀ i k, AddCommGroup (π i k)]
    {ι : ∀ i, G i →+ π i n} {ρ : ∀ i, π i n →+ G i}
    (h : ∀ i, IsEilenbergMacLaneGraded (G i) n (π i) (ι i) (ρ i)) :
    (IsEilenbergMacLaneGraded.pi h).degreeAddEquiv =
      AddEquiv.piCongrRight (fun i ↦ (h i).degreeAddEquiv) :=
  rfl

/-- Evaluating the canonical degree-$n$ additive group isomorphism of an indexed product graded
group family on a family $g$ at index $i$ yields $\iota_i(g_i)$. -/
@[grind =]
lemma IsEilenbergMacLaneGraded.pi_degreeAddEquiv_apply {I : Type*} {G : I → Type*}
    [∀ i, AddCommGroup (G i)] {π : I → ℕ → Type*} [∀ i k, AddCommGroup (π i k)]
    {ι : ∀ i, G i →+ π i n} {ρ : ∀ i, π i n →+ G i}
    (h : ∀ i, IsEilenbergMacLaneGraded (G i) n (π i) (ι i) (ρ i)) (g : ∀ i, G i) (i : I) :
    (IsEilenbergMacLaneGraded.pi h).degreeAddEquiv g i = ι i (g i) :=
  rfl

/-- Evaluating the inverse of the canonical degree-$n$ additive group isomorphism of an indexed
product graded group family on a family $x$ at index $i$ yields $\rho_i(x_i)$. -/
@[grind =]
lemma IsEilenbergMacLaneGraded.pi_degreeAddEquiv_symm_apply {I : Type*} {G : I → Type*}
    [∀ i, AddCommGroup (G i)] {π : I → ℕ → Type*} [∀ i k, AddCommGroup (π i k)]
    {ι : ∀ i, G i →+ π i n} {ρ : ∀ i, π i n →+ G i}
    (h : ∀ i, IsEilenbergMacLaneGraded (G i) n (π i) (ι i) (ρ i)) (x : ∀ i, π i n) (i : I) :
    (IsEilenbergMacLaneGraded.pi h).degreeAddEquiv.symm x i = ρ i (x i) :=
  rfl

/-- The canonical degreewise comparison isomorphism between two indexed product graded
$K(\prod_{i \in I} G_i, n)$ group families decomposes via `AddEquiv.piCongrRight` into the
coordinatewise comparison isomorphisms in every degree $k \in \mathbb{N}$. -/
@[grind =]
theorem IsEilenbergMacLaneGraded.pi_gradedAddEquiv {I : Type*} {G : I → Type*}
    [∀ i, AddCommGroup (G i)]
    {π : I → ℕ → Type*} {π' : I → ℕ → Type*}
    [∀ i k, AddCommGroup (π i k)] [∀ i k, AddCommGroup (π' i k)]
    {ι : ∀ i, G i →+ π i n} {ρ : ∀ i, π i n →+ G i}
    {ι' : ∀ i, G i →+ π' i n} {ρ' : ∀ i, π' i n →+ G i}
    (h : ∀ i, IsEilenbergMacLaneGraded (G i) n (π i) (ι i) (ρ i))
    (h' : ∀ i, IsEilenbergMacLaneGraded (G i) n (π' i) (ι' i) (ρ' i)) (k : ℕ) :
    (IsEilenbergMacLaneGraded.pi h).gradedAddEquiv (IsEilenbergMacLaneGraded.pi h') k =
      AddEquiv.piCongrRight (fun i ↦ (h i).gradedAddEquiv (h' i) k) := by
  by_cases hk : k = n
  · subst hk
    apply AddEquiv.ext
    intro x
    funext i
    rw [IsEilenbergMacLaneGraded.gradedAddEquiv_apply_self]
    exact ((h i).gradedAddEquiv_apply_self (h' i) (x i)).symm
  · apply AddEquiv.ext
    intro x
    exact ((IsEilenbergMacLaneGraded.pi h').eq_zero_of_ne hk _).trans
      ((IsEilenbergMacLaneGraded.pi h').eq_zero_of_ne hk _).symm

end GradedProducts

section TopologicalRealization

universe u v

open scoped Topology

/-- Given an additive commutative group $G$, a pointed topological space $(X, x_0)$, a degree
$n = m + 2 \ge 2$, and a multiplicative group isomorphism
$e : \pi_{m+2}(X, x_0) \simeq \mathrm{Multiplicative}(G)$, the induced additive inclusion
homomorphism $G \to \widetilde{\pi}^{\mathrm{ab}}_{m+2}(X, x_0)$
(`ReducedAbelianizedHomotopyGroup`) transporting $e^{-1}$ across
`reducedAbelianizedHomotopyGroupAddTwoMulEquiv`. -/
@[expose]
noncomputable def eilenbergMacLaneSpaceIota {G : Type u} [AddCommGroup G]
    (X : Type v) [TopologicalSpace X] (x₀ : X) (m : ℕ)
    (e : π_ (m + 2) X x₀ ≃* Multiplicative G) :
    G →+ ReducedAbelianizedHomotopyGroup X x₀ (m + 2) :=
  (AddEquiv.toMultiplicative.symm
    ((reducedAbelianizedHomotopyGroupAddTwoMulEquiv X x₀ m).trans e)).symm.toAddMonoidHom

/-- Definitional unfolding of `eilenbergMacLaneSpaceIota`. -/
lemma eilenbergMacLaneSpaceIota_def {G : Type u} [AddCommGroup G]
    (X : Type v) [TopologicalSpace X] (x₀ : X) (m : ℕ)
    (e : π_ (m + 2) X x₀ ≃* Multiplicative G) :
    eilenbergMacLaneSpaceIota X x₀ m e =
      (AddEquiv.toMultiplicative.symm
        ((reducedAbelianizedHomotopyGroupAddTwoMulEquiv X x₀ m).trans e)).symm.toAddMonoidHom :=
  rfl

/-- Pointwise evaluation of `eilenbergMacLaneSpaceIota`. -/
@[simp, grind =]
lemma eilenbergMacLaneSpaceIota_apply {G : Type u} [AddCommGroup G]
    (X : Type v) [TopologicalSpace X] (x₀ : X) (m : ℕ)
    (e : π_ (m + 2) X x₀ ≃* Multiplicative G) (g : G) :
    eilenbergMacLaneSpaceIota X x₀ m e g =
      Multiplicative.toAdd ((reducedAbelianizedHomotopyGroupAddTwoMulEquiv X x₀ m).symm
        (e.symm (Multiplicative.ofAdd g))) :=
  rfl

/-- Given an additive commutative group $G$, a pointed topological space $(X, x_0)$, a degree
$n = m + 2 \ge 2$, and a multiplicative group isomorphism
$e : \pi_{m+2}(X, x_0) \simeq \mathrm{Multiplicative}(G)$, the induced additive retraction
homomorphism $\widetilde{\pi}^{\mathrm{ab}}_{m+2}(X, x_0) \to G$
(`ReducedAbelianizedHomotopyGroup`) transporting $e$ across
`reducedAbelianizedHomotopyGroupAddTwoMulEquiv`. -/
@[expose]
noncomputable def eilenbergMacLaneSpaceRho {G : Type u} [AddCommGroup G]
    (X : Type v) [TopologicalSpace X] (x₀ : X) (m : ℕ)
    (e : π_ (m + 2) X x₀ ≃* Multiplicative G) :
    ReducedAbelianizedHomotopyGroup X x₀ (m + 2) →+ G :=
  (AddEquiv.toMultiplicative.symm
    ((reducedAbelianizedHomotopyGroupAddTwoMulEquiv X x₀ m).trans e)).toAddMonoidHom

/-- Definitional unfolding of `eilenbergMacLaneSpaceRho`. -/
lemma eilenbergMacLaneSpaceRho_def {G : Type u} [AddCommGroup G]
    (X : Type v) [TopologicalSpace X] (x₀ : X) (m : ℕ)
    (e : π_ (m + 2) X x₀ ≃* Multiplicative G) :
    eilenbergMacLaneSpaceRho X x₀ m e =
      (AddEquiv.toMultiplicative.symm
        ((reducedAbelianizedHomotopyGroupAddTwoMulEquiv X x₀ m).trans e)).toAddMonoidHom :=
  rfl

/-- Pointwise evaluation of `eilenbergMacLaneSpaceRho`. -/
@[simp, grind =]
lemma eilenbergMacLaneSpaceRho_apply {G : Type u} [AddCommGroup G]
    (X : Type v) [TopologicalSpace X] (x₀ : X) (m : ℕ)
    (e : π_ (m + 2) X x₀ ≃* Multiplicative G)
    (x : ReducedAbelianizedHomotopyGroup X x₀ (m + 2)) :
    eilenbergMacLaneSpaceRho X x₀ m e x =
      Multiplicative.toAdd
        (e (reducedAbelianizedHomotopyGroupAddTwoMulEquiv X x₀ m (Multiplicative.ofAdd x))) :=
  rfl

/-- Every pointed topological Eilenberg–Mac Lane space $(X, x_0)$ of type $K(G, m + 2)$
(`TauCeti.IsEilenbergMacLaneSpace` for $\mathrm{Multiplicative}(G)$) equipped with a multiplicative
isomorphism $e : \pi_{m+2}(X, x_0) \simeq \mathrm{Multiplicative}(G)$ induces a graded
Eilenberg–Mac Lane $K(G, m + 2)$ group family on `ReducedAbelianizedHomotopyGroup` via
`eilenbergMacLaneSpaceIota` and `eilenbergMacLaneSpaceRho`. -/
theorem isEilenbergMacLaneGraded_reducedAbelianizedHomotopyGroup_of_isEilenbergMacLaneSpace
    {G : Type u} [AddCommGroup G] {X : Type v} [TopologicalSpace X] {x₀ : X} {m : ℕ}
    (hX : TauCeti.IsEilenbergMacLaneSpace (Multiplicative G) (m + 2) X x₀)
    (e : π_ (m + 2) X x₀ ≃* Multiplicative G) :
    IsEilenbergMacLaneGraded G (m + 2) (ReducedAbelianizedHomotopyGroup X x₀)
      (eilenbergMacLaneSpaceIota X x₀ m e) (eilenbergMacLaneSpaceRho X x₀ m e) := by
  let φ : ReducedAbelianizedHomotopyGroup X x₀ (m + 2) ≃+ G :=
    AddEquiv.toMultiplicative.symm
      ((reducedAbelianizedHomotopyGroupAddTwoMulEquiv X x₀ m).trans e)
  rw [isEilenbergMacLaneGraded_iff_forall]
  refine ⟨⟨fun g ↦ φ.apply_symm_apply g, fun x ↦ φ.symm_apply_apply x⟩, fun k hk x ↦ ?_⟩
  match k with
  | 0 => exact Subsingleton.elim x 0
  | 1 =>
    have hsub1 : Subsingleton (π_ 1 X x₀) := hX.subsingleton_homotopyGroup (by omega)
    have hsubAb : Subsingleton (Group.Abelianization (π_ 1 X x₀)) :=
      QuotientGroup.mk_surjective.subsingleton
    have hsubGrp : Subsingleton (ReducedAbelianizedHomotopyGroup X x₀ 1) :=
      ((reducedAbelianizedHomotopyGroupOneMulEquiv X x₀).injective.comp
        Multiplicative.ofAdd.injective).subsingleton
    exact Subsingleton.elim x 0
  | r + 2 =>
    have hsubr : Subsingleton (π_ (r + 2) X x₀) := hX.subsingleton_homotopyGroup hk
    have hsubGrp : Subsingleton (ReducedAbelianizedHomotopyGroup X x₀ (r + 2)) :=
      ((reducedAbelianizedHomotopyGroupAddTwoMulEquiv X x₀ r).injective.comp
        Multiplicative.ofAdd.injective).subsingleton
    exact Subsingleton.elim x 0

/-- Canonical degreewise additive group isomorphism identifying `ReducedAbelianizedHomotopyGroup` of
a pointed topological Eilenberg–Mac Lane space $(X, x_0)$ of type $K(G, m + 2)$ with
`eilenbergMacLaneModel` for $(G, m + 2)$ in every degree $k \in \mathbb{N}$. -/
@[expose]
noncomputable def reducedAbelianizedHomotopyGroupEilenbergMacLaneEquiv
    {G : Type u} [AddCommGroup G] {X : Type v} [TopologicalSpace X] {x₀ : X} {m : ℕ}
    (hX : TauCeti.IsEilenbergMacLaneSpace (Multiplicative G) (m + 2) X x₀)
    (e : π_ (m + 2) X x₀ ≃* Multiplicative G) (k : ℕ) :
    ReducedAbelianizedHomotopyGroup X x₀ k ≃+ eilenbergMacLaneModel G (m + 2) k :=
  (isEilenbergMacLaneGraded_reducedAbelianizedHomotopyGroup_of_isEilenbergMacLaneSpace
    hX e).gradedAddEquiv (isEilenbergMacLaneGraded_eilenbergMacLaneModel G (m + 2)) k

/-- Definitional unfolding of `reducedAbelianizedHomotopyGroupEilenbergMacLaneEquiv`. -/
lemma reducedAbelianizedHomotopyGroupEilenbergMacLaneEquiv_def
    {G : Type u} [AddCommGroup G] {X : Type v} [TopologicalSpace X] {x₀ : X} {m : ℕ}
    (hX : TauCeti.IsEilenbergMacLaneSpace (Multiplicative G) (m + 2) X x₀)
    (e : π_ (m + 2) X x₀ ≃* Multiplicative G) (k : ℕ) :
    reducedAbelianizedHomotopyGroupEilenbergMacLaneEquiv hX e k =
      (isEilenbergMacLaneGraded_reducedAbelianizedHomotopyGroup_of_isEilenbergMacLaneSpace
        hX e).gradedAddEquiv
        (isEilenbergMacLaneGraded_eilenbergMacLaneModel G (m + 2)) k :=
  rfl

/-- Forward evaluation of `reducedAbelianizedHomotopyGroupEilenbergMacLaneEquiv` in degree
$m + 2$. -/
@[simp, grind =]
lemma reducedAbelianizedHomotopyGroupEilenbergMacLaneEquiv_apply_self
    {G : Type u} [AddCommGroup G] {X : Type v} [TopologicalSpace X] {x₀ : X} {m : ℕ}
    (hX : TauCeti.IsEilenbergMacLaneSpace (Multiplicative G) (m + 2) X x₀)
    (e : π_ (m + 2) X x₀ ≃* Multiplicative G)
    (x : ReducedAbelianizedHomotopyGroup X x₀ (m + 2)) :
    reducedAbelianizedHomotopyGroupEilenbergMacLaneEquiv hX e (m + 2) x =
      eilenbergMacLaneIota G (m + 2) (eilenbergMacLaneSpaceRho X x₀ m e x) := by
  rw [reducedAbelianizedHomotopyGroupEilenbergMacLaneEquiv_def,
    IsEilenbergMacLaneGraded.gradedAddEquiv_apply_self]

/-- Inverse evaluation of `reducedAbelianizedHomotopyGroupEilenbergMacLaneEquiv` in degree
$m + 2$. -/
@[simp, grind =]
lemma reducedAbelianizedHomotopyGroupEilenbergMacLaneEquiv_symm_apply_self
    {G : Type u} [AddCommGroup G] {X : Type v} [TopologicalSpace X] {x₀ : X} {m : ℕ}
    (hX : TauCeti.IsEilenbergMacLaneSpace (Multiplicative G) (m + 2) X x₀)
    (e : π_ (m + 2) X x₀ ≃* Multiplicative G)
    (y : eilenbergMacLaneModel G (m + 2) (m + 2)) :
    (reducedAbelianizedHomotopyGroupEilenbergMacLaneEquiv hX e (m + 2)).symm y =
      eilenbergMacLaneSpaceIota X x₀ m e (eilenbergMacLaneRho G (m + 2) y) := by
  rw [reducedAbelianizedHomotopyGroupEilenbergMacLaneEquiv_def,
    IsEilenbergMacLaneGraded.gradedAddEquiv_symm_apply_self]

/-- Outside degree $m + 2$, `reducedAbelianizedHomotopyGroupEilenbergMacLaneEquiv` vanishes. -/
@[grind =]
lemma reducedAbelianizedHomotopyGroupEilenbergMacLaneEquiv_eq_zero_of_ne
    {G : Type u} [AddCommGroup G] {X : Type v} [TopologicalSpace X] {x₀ : X} {m k : ℕ}
    (hX : TauCeti.IsEilenbergMacLaneSpace (Multiplicative G) (m + 2) X x₀)
    (e : π_ (m + 2) X x₀ ≃* Multiplicative G) (hk : k ≠ m + 2)
    (x : ReducedAbelianizedHomotopyGroup X x₀ k) :
    reducedAbelianizedHomotopyGroupEilenbergMacLaneEquiv hX e k x = 0 :=
  (isEilenbergMacLaneGraded_eilenbergMacLaneModel G (m + 2)).eq_zero_of_ne hk _

/-- Existential bridge from `TauCeti.IsEilenbergMacLaneSpace`: every pointed topological
Eilenberg–Mac Lane space $(X, x_0)$ of type $K(G, m + 2)$ admits structure homomorphisms equipping
`ReducedAbelianizedHomotopyGroup` with a graded Eilenberg–Mac Lane $K(G, m + 2)$ structure. -/
theorem IsEilenbergMacLaneSpace.exists_isEilenbergMacLaneGraded
    {G : Type u} [AddCommGroup G] {X : Type v} [TopologicalSpace X] {x₀ : X} {m : ℕ}
    (hX : TauCeti.IsEilenbergMacLaneSpace (Multiplicative G) (m + 2) X x₀) :
    ∃ (ι : G →+ ReducedAbelianizedHomotopyGroup X x₀ (m + 2))
      (ρ : ReducedAbelianizedHomotopyGroup X x₀ (m + 2) →+ G),
      IsEilenbergMacLaneGraded G (m + 2) (ReducedAbelianizedHomotopyGroup X x₀) ι ρ := by
  obtain ⟨e⟩ := hX.nonempty_homotopyGroupMulEquiv
  exact ⟨eilenbergMacLaneSpaceIota X x₀ m e, eilenbergMacLaneSpaceRho X x₀ m e,
    isEilenbergMacLaneGraded_reducedAbelianizedHomotopyGroup_of_isEilenbergMacLaneSpace hX e⟩

end TopologicalRealization

section GradedExamples

/-- In degree $n$, `eilenbergMacLaneModel` for $(G, n)$ is `Nontrivial` whenever $G$ is
`Nontrivial`. -/
lemma nontrivial_eilenbergMacLaneModel_self (G : Type*) [AddCommGroup G] [Nontrivial G] (n : ℕ) :
    Nontrivial (eilenbergMacLaneModel G n n) :=
  (isEilenbergMacLaneGraded_eilenbergMacLaneModel G n).degreeAddEquiv.symm.nontrivial

/-- Concrete non-vacuity witness: the canonical integer Eilenberg–Mac Lane model
(`eilenbergMacLaneModel` over $\mathbb{Z}$ in degree $n$) satisfies `IsEilenbergMacLaneGraded`. -/
theorem isEilenbergMacLaneGraded_int (n : ℕ) :
    IsEilenbergMacLaneGraded ℤ n (eilenbergMacLaneModel ℤ n)
      (eilenbergMacLaneIota ℤ n) (eilenbergMacLaneRho ℤ n) :=
  isEilenbergMacLaneGraded_eilenbergMacLaneModel ℤ n

/-- In every degree $n \in \mathbb{N}$, there exists a graded $K(\mathbb{Z}, n)$ group family whose
$n$-th homotopy group is nontrivial. -/
theorem exists_nontrivial_isEilenbergMacLaneGraded (n : ℕ) :
    ∃ (π : ℕ → Type) (inst : ∀ k, AddCommGroup (π k))
      (ι : ℤ →+ π n) (ρ : π n →+ ℤ),
      Nontrivial (π n) ∧ @IsEilenbergMacLaneGraded ℤ inferInstance n π inst ι ρ := by
  have : Nontrivial ℤ := ⟨⟨0, 1, Int.zero_ne_one⟩⟩
  exact ⟨eilenbergMacLaneModel ℤ n, inferInstance,
    eilenbergMacLaneIota ℤ n, eilenbergMacLaneRho ℤ n,
    nontrivial_eilenbergMacLaneModel_self ℤ n, isEilenbergMacLaneGraded_int n⟩

/-- Concrete non-vacuity witness: the binary product of two canonical integer Eilenberg–Mac Lane
models is a graded $K(\mathbb{Z} \times \mathbb{Z}, n)$ group family. -/
theorem isEilenbergMacLaneGraded_prod_int (n : ℕ) :
    IsEilenbergMacLaneGraded (ℤ × ℤ) n
      (fun k ↦ eilenbergMacLaneModel ℤ n k × eilenbergMacLaneModel ℤ n k)
      (AddMonoidHom.prodMap (eilenbergMacLaneIota ℤ n) (eilenbergMacLaneIota ℤ n))
      (AddMonoidHom.prodMap (eilenbergMacLaneRho ℤ n) (eilenbergMacLaneRho ℤ n)) :=
  (isEilenbergMacLaneGraded_int n).prod (isEilenbergMacLaneGraded_int n)

/-- Concrete non-vacuity witness: the indexed product over $\{0, 1\}$ (`Fin`) of canonical integer
Eilenberg–Mac Lane models is a graded $K(\{0, 1\} \to \mathbb{Z}, n)$ group family. -/
theorem isEilenbergMacLaneGraded_pi_finTwo_int (n : ℕ) :
    IsEilenbergMacLaneGraded (Fin 2 → ℤ) n (fun k ↦ Fin 2 → eilenbergMacLaneModel ℤ n k)
      (AddMonoidHom.piMap fun _ ↦ eilenbergMacLaneIota ℤ n)
      (AddMonoidHom.piMap fun _ ↦ eilenbergMacLaneRho ℤ n) :=
  IsEilenbergMacLaneGraded.pi (fun _ : Fin 2 ↦ isEilenbergMacLaneGraded_int n)

/-- In every degree $n \in \mathbb{N}$, there exists an indexed product graded
$K(\{0, 1\} \to \mathbb{Z}, n)$ group family (indexed by `Fin`) whose $n$-th homotopy group is
`Nontrivial`. -/
theorem exists_nontrivial_isEilenbergMacLaneGraded_pi (n : ℕ) :
    ∃ (π : ℕ → Type) (inst : ∀ k, AddCommGroup (π k))
      (ι : (Fin 2 → ℤ) →+ π n) (ρ : π n →+ (Fin 2 → ℤ)),
      Nontrivial (π n) ∧ @IsEilenbergMacLaneGraded (Fin 2 → ℤ) inferInstance n π inst ι ρ := by
  have : Nontrivial ℤ := ⟨⟨0, 1, Int.zero_ne_one⟩⟩
  have : Nontrivial (eilenbergMacLaneModel ℤ n n) := nontrivial_eilenbergMacLaneModel_self ℤ n
  exact ⟨fun k ↦ Fin 2 → eilenbergMacLaneModel ℤ n k, inferInstance, _, _,
    Pi.nontrivial, isEilenbergMacLaneGraded_pi_finTwo_int n⟩

/-- Universal non-tautology for constant families: for any nontrivial additive commutative group
$G$, degree $n \in \mathbb{N}$, and arbitrary homomorphisms $\iota : G \to G$ and $\rho : G \to G$,
the constant graded group family $k \mapsto G$ is not a graded Eilenberg–Mac Lane $K(G, n)$ group
family, because degree $n + 1 \ne n$ does not vanish. -/
theorem not_isEilenbergMacLaneGraded_const (G : Type*) [AddCommGroup G] [Nontrivial G] (n : ℕ)
    (ι : G →+ G) (ρ : G →+ G) :
    ¬ IsEilenbergMacLaneGraded G n (fun _ ↦ G) ι ρ := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (0 : G)
  exact hg (h.eq_zero_of_ne (Nat.succ_ne_self n) g)

/-- On a nontrivial additive commutative group $G$, replacing the structure maps by zero yields a
non-example of `IsEilenbergMacLaneGraded`. -/
theorem not_isEilenbergMacLaneGraded_zero (G : Type*) [AddCommGroup G] [Nontrivial G] (n : ℕ) :
    ¬ IsEilenbergMacLaneGraded G n (eilenbergMacLaneModel G n) 0 0 := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (0 : G)
  have hzero :
      (0 : eilenbergMacLaneModel G n n →+ G) ((0 : G →+ eilenbergMacLaneModel G n n) g) = g :=
    h.rho_iota g
  simp only [AddMonoidHom.zero_apply] at hzero
  exact hg hzero.symm

end GradedExamples

end PaperLib.AlgebraicTopology
