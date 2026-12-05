module

public import PaperLib.Algebra.YangBaxter.SetTheoretic
public import Mathlib.Order.Lattice

/-!
# Quasi-Bijective, Matched-Product, and Strong-Semilattice Yang--Baxter Solutions

This module develops three foundational constructions for set-theoretic solutions of the braid
(Yang--Baxter) equation:

1. **Commuting semigroup inverses and quasi-bijective solutions**: `YangBaxter.IsCommInverse`
   and `YangBaxter.IsQuasiBijective`, with symmetry, uniqueness, `YangBaxter.SolEquiv`
   invariance, and embeddings from bijective and $r^3 = r$ solutions.
2. **Quasi-left, quasi-right, and quasi-non-degenerate maps**:
   `YangBaxter.IsQuasiLeftNondegenerate`, `YangBaxter.IsQuasiRightNondegenerate`, and
   `YangBaxter.IsQuasiNondegenerate`, with uniqueness of commuting translation inverses,
   implication from classical left-right non-degeneracy, `YangBaxter.SolEquiv` invariance,
   and nontrivial separation witnesses.
3. **Matched products of set-theoretic solutions**: `YangBaxter.MatchedProductSolSystem` and
   `YangBaxter.matchedProductSol`, proving under standard Lean axioms that the matched product
   of two set-theoretic Yang--Baxter solutions is again a set-theoretic Yang--Baxter solution,
   with a nontrivial twisted example.
4. **Strong semilattices of set-theoretic solutions**: `YangBaxter.SolStrongSemilatticeBundle`
   and `YangBaxter.strongSemilatticeSol`, proving under standard Lean axioms that the strong
   semilattice sum over a meet-semilattice is a Yang--Baxter solution, with fiber
   homomorphisms and a varying-fiber witness.

## Main declarations

- `YangBaxter.IsCommInverse`, `YangBaxter.IsQuasiBijective`,
  `YangBaxter.IsQuasiBijective.existsUnique_inv`,
  `YangBaxter.IsYBESolution.isQuasiBijective_of_bijective`,
  `YangBaxter.IsYBESolution.isQuasiBijective_of_cube_eq`, `YangBaxter.IsQuasiBijective.solEquiv`.
- `YangBaxter.IsQuasiLeftNondegenerate`, `YangBaxter.IsQuasiRightNondegenerate`,
  `YangBaxter.IsQuasiNondegenerate`, `YangBaxter.isQuasiLeftNondegenerate_unique`,
  `YangBaxter.isQuasiRightNondegenerate_unique`,
  `YangBaxter.IsLeftRightNondegenerate.isQuasiNondegenerate`,
  `YangBaxter.IsQuasiNondegenerate.solEquiv`, and separation witnesses.
- `YangBaxter.MatchedProductSolSystem`, `YangBaxter.matchedProductSol`,
  `YangBaxter.ybeLeft_matchedProductSol`, `YangBaxter.ybeRight_matchedProductSol`,
  `YangBaxter.isYBESolution_matchedProductSol`, and nontrivial twisted witness.
- `YangBaxter.SolStrongSemilatticeBundle`, `YangBaxter.strongSemilatticeSol`,
  `YangBaxter.strongSemilatticeSol_of_le`, `YangBaxter.strongSemilatticeSol_mk_mk`,
  `YangBaxter.isYBESolution_strongSemilatticeSol`, and varying-fiber witness.
-/

public section

namespace YangBaxter

/-! ### Section 1: Commuting Semigroup Inverses and Quasi-Bijectivity -/

section QuasiBijective
variable {X : Type*}

/-- A map $g : X \to X$ is a **commuting semigroup inverse** of $f : X \to X$ if
$f \circ g \circ f = f$, $g \circ f \circ g = g$, and $f \circ g = g \circ f$. -/
def IsCommInverse (f g : X → X) : Prop :=
  f ∘ g ∘ f = f ∧ g ∘ f ∘ g = g ∧ f ∘ g = g ∘ f

lemma isCommInverse_def (f g : X → X) :
    IsCommInverse f g = (f ∘ g ∘ f = f ∧ g ∘ f ∘ g = g ∧ f ∘ g = g ∘ f) := (rfl)

@[simp, grind =] lemma isCommInverse_iff (f g : X → X) :
    IsCommInverse f g ↔ f ∘ g ∘ f = f ∧ g ∘ f ∘ g = g ∧ f ∘ g = g ∘ f := Iff.rfl

/-- Symmetry of `YangBaxter.IsCommInverse`. -/
theorem IsCommInverse.symm {f g : X → X} (h : IsCommInverse f g) : IsCommInverse g f :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Uniqueness of the commuting semigroup inverse of a self-map $f : X \to X$. -/
theorem IsCommInverse.unique {f g h : X → X}
    (hg : IsCommInverse f g) (hh : IsCommInverse f h) : g = h := by
  have hidem : f ∘ g = f ∘ h := by
    calc f ∘ g = (f ∘ h ∘ f) ∘ g := by rw [hh.1]
      _ = (h ∘ f) ∘ (g ∘ f) := by
          change (f ∘ h) ∘ (f ∘ g) = _; rw [hh.2.2, hg.2.2]
      _ = h ∘ f := by change h ∘ (f ∘ g ∘ f) = h ∘ f; rw [hg.1]
      _ = f ∘ h := hh.2.2.symm
  calc g = g ∘ (f ∘ g) := hg.2.1.symm
    _ = g ∘ (f ∘ h) := by rw [hidem]
    _ = (h ∘ f) ∘ h := by
        change (g ∘ f) ∘ h = (h ∘ f) ∘ h; rw [← hg.2.2, hidem, hh.2.2]
    _ = h := hh.2.1

/-- If $f \circ f \circ f = f$, then $f$ is its own commuting semigroup inverse. -/
theorem isCommInverse_of_cube_eq {f : X → X} (h : f ∘ f ∘ f = f) : IsCommInverse f f :=
  ⟨h, h, rfl⟩

/-- Any bijection $f : X \to X$ has its two-sided inverse as a commuting semigroup inverse. -/
theorem isCommInverse_of_bijective {f : X → X} (hf : Function.Bijective f) :
    IsCommInverse f (Equiv.ofBijective f hf).symm := by
  let e := Equiv.ofBijective f hf
  refine ⟨funext fun x ↦ e.apply_symm_apply (f x),
    funext fun x ↦ e.symm_apply_apply (e.symm x),
    funext fun x ↦ (e.apply_symm_apply x).trans (e.symm_apply_apply x).symm⟩

/-- Conjugation by a bijection preserves `YangBaxter.IsCommInverse`. -/
theorem IsCommInverse.conj {X' : Type*} {f g : X → X}
    (h : IsCommInverse f g) (e : X ≃ X') :
    IsCommInverse (e ∘ f ∘ e.symm) (e ∘ g ∘ e.symm) := by
  refine ⟨funext fun x ↦ ?_, funext fun x ↦ ?_, funext fun x ↦ ?_⟩ <;>
    simp only [Function.comp_apply, e.symm_apply_apply]
  · exact congrArg e (congr_fun h.1 (e.symm x))
  · exact congrArg e (congr_fun h.2.1 (e.symm x))
  · exact congrArg e (congr_fun h.2.2 (e.symm x))

/-- If $g$ is a commuting inverse of $f$, every value of $f$ lies in the image of $f \circ f$. -/
theorem IsCommInverse.range_comp_self {f g : X → X} (h : IsCommInverse f g) (x : X) :
    ∃ y : X, f (f y) = f x :=
  ⟨g x, congr_fun (by rw [h.2.2]; exact h.1 : f ∘ f ∘ g = f) x⟩

/-- A map $r : X \times X \to X \times X$ is **quasi-bijective** if there exists a set-theoretic
Yang--Baxter solution $r' : X \times X \to X \times X$ that is a commuting semigroup inverse of
$r$. -/
def IsQuasiBijective (r : X × X → X × X) : Prop :=
  ∃ r' : X × X → X × X, IsYBESolution r' ∧ IsCommInverse r r'

lemma isQuasiBijective_def (r : X × X → X × X) :
    IsQuasiBijective r = (∃ r' : X × X → X × X, IsYBESolution r' ∧ IsCommInverse r r') := (rfl)

@[simp, grind =] lemma isQuasiBijective_iff (r : X × X → X × X) :
    IsQuasiBijective r ↔ ∃ r' : X × X → X × X, IsYBESolution r' ∧ IsCommInverse r r' := Iff.rfl

/-- Uniqueness of the commuting Yang--Baxter inverse witnessing quasi-bijectivity. -/
theorem IsQuasiBijective.existsUnique_inv {r : X × X → X × X} (h : IsQuasiBijective r) :
    ∃! r' : X × X → X × X, IsYBESolution r' ∧ IsCommInverse r r' := by
  obtain ⟨r', hr', hinv⟩ := h
  exact ⟨r', ⟨hr', hinv⟩, fun _ ⟨_, hinv''⟩ ↦ (hinv.unique hinv'').symm⟩

/-- Every bijective set-theoretic Yang--Baxter solution is quasi-bijective. -/
theorem IsYBESolution.isQuasiBijective_of_bijective {r : X × X → X × X}
    (hr : IsYBESolution r) (hbij : Function.Bijective r) : IsQuasiBijective r := by
  let e := Equiv.ofBijective r hbij; let r' : X × X → X × X := e.symm
  have hr1 : ∀ p, r (r' p) = p := e.apply_symm_apply
  have hr2 : ∀ p, r' (r p) = p := e.symm_apply_apply
  have h12 : ∀ t, map12 r' (map12 r t) = t := fun ⟨_, _, _⟩ ↦ by
    simp only [map12_apply, Prod.mk.eta, hr2]
  have h23 : ∀ t, map23 r' (map23 r t) = t := fun ⟨_, _, _⟩ ↦ by simp only [map23_def, hr2]
  have h23' : ∀ t, map23 r (map23 r' t) = t := fun ⟨_, _, _⟩ ↦ by simp only [map23_def, hr1]
  have h12' : ∀ t, map12 r (map12 r' t) = t := fun ⟨_, _, _⟩ ↦ by
    simp only [map12_apply, Prod.mk.eta, hr1]
  refine ⟨r', (isYBESolution_iff_forall r').mpr fun x y z ↦ ?_, isCommInverse_of_bijective hbij⟩
  let t := map23 r' (map12 r' (map23 r' (x, y, z)))
  have hy := (isYBESolution_iff_forall r).mp hr t.1 t.2.1 t.2.2
  change map12 r (map23 r (map12 r t)) = map23 r (map12 r (map23 r t)) at hy
  rw [show map23 r (map12 r (map23 r t)) = (x, y, z) by simp only [t, h23', h12']] at hy
  simpa only [h12, h23] using (congrArg (fun u ↦ map12 r' (map23 r' (map12 r' u))) hy).symm

/-- Any set-theoretic Yang--Baxter solution satisfying $r \circ r \circ r = r$ is
quasi-bijective, witnessed by $r$ itself. -/
theorem IsYBESolution.isQuasiBijective_of_cube_eq {r : X × X → X × X}
    (hr : IsYBESolution r) (hcube : r ∘ r ∘ r = r) : IsQuasiBijective r :=
  ⟨r, hr, isCommInverse_of_cube_eq hcube⟩

/-- Invariance of `YangBaxter.IsQuasiBijective` under `YangBaxter.SolEquiv`. -/
theorem IsQuasiBijective.solEquiv {X' : Type*} {r : X × X → X × X} {r' : X' × X' → X' × X'}
    (h : IsQuasiBijective r) (e : SolEquiv r r') : IsQuasiBijective r' := by
  obtain ⟨s, hs, hinv⟩ := h
  let E : X × X ≃ X' × X' := Equiv.prodCongr e.toEquiv e.toEquiv
  let s' : X' × X' → X' × X' := E ∘ s ∘ E.symm
  have hs_equiv : SolEquiv s s' :=
    { toEquiv := e.toEquiv
      map_sol := fun x y ↦ by
        have hxy : E.symm (e.toFun x, e.toFun y) = (x, y) :=
          Prod.ext (e.toEquiv.symm_apply_apply x) (e.toEquiv.symm_apply_apply y)
        change E (s (E.symm (e.toFun x, e.toFun y))) =
          (e.toFun (s (x, y)).1, e.toFun (s (x, y)).2)
        rw [hxy]; rfl }
  have hr' : r' = E ∘ r ∘ E.symm := funext fun ⟨x', y'⟩ ↦ by
    have hpair := e.map_pair (SolEquiv.symm e x') (SolEquiv.symm e y')
    rw [SolEquiv.apply_symm_apply, SolEquiv.apply_symm_apply] at hpair; exact hpair
  refine ⟨s', hs_equiv.isYBESolution_iff.mp hs, ?_⟩
  rw [hr']; exact hinv.conj E

/-- Equivalence of `YangBaxter.IsQuasiBijective` across `YangBaxter.SolEquiv`. -/
theorem SolEquiv.isQuasiBijective_iff {X' : Type*} {r : X × X → X × X}
    {r' : X' × X' → X' × X'} (e : SolEquiv r r') :
    IsQuasiBijective r ↔ IsQuasiBijective r' :=
  ⟨fun h ↦ h.solEquiv e, fun h ↦ h.solEquiv (SolEquiv.symm e)⟩

end QuasiBijective

/-! ### Section 2: Quasi-Left, Quasi-Right, and Quasi-Non-Degeneracy -/

section QuasiNondegenerate
variable {X : Type*}

/-- A map $r : X \times X \to X \times X$ is **quasi-left non-degenerate** if each $\lambda_x$
admits a commuting inverse $f$ whose idempotent $\lambda_x \circ f$ commutes with every
$\lambda_y$. -/
def IsQuasiLeftNondegenerate (r : X × X → X × X) : Prop :=
  ∀ x : X, ∃ f : X → X, IsCommInverse (ybeLeft r x) f ∧
    ∀ y : X, (ybeLeft r x ∘ f) ∘ ybeLeft r y = ybeLeft r y ∘ (ybeLeft r x ∘ f)

lemma isQuasiLeftNondegenerate_def (r : X × X → X × X) :
    IsQuasiLeftNondegenerate r = (∀ x : X, ∃ f : X → X, IsCommInverse (ybeLeft r x) f ∧
      ∀ y : X, (ybeLeft r x ∘ f) ∘ ybeLeft r y = ybeLeft r y ∘ (ybeLeft r x ∘ f)) := (rfl)

@[simp, grind =] lemma isQuasiLeftNondegenerate_iff (r : X × X → X × X) :
    IsQuasiLeftNondegenerate r ↔ ∀ x : X, ∃ f : X → X, IsCommInverse (ybeLeft r x) f ∧
      ∀ y : X, (ybeLeft r x ∘ f) ∘ ybeLeft r y = ybeLeft r y ∘ (ybeLeft r x ∘ f) := Iff.rfl

/-- A map $r : X \times X \to X \times X$ is **quasi-right non-degenerate** if each $\rho_x$
admits a commuting inverse $g$ whose idempotent $\rho_x \circ g$ commutes with every
$\rho_y$. -/
def IsQuasiRightNondegenerate (r : X × X → X × X) : Prop :=
  ∀ x : X, ∃ g : X → X, IsCommInverse (ybeRight r x) g ∧
    ∀ y : X, (ybeRight r x ∘ g) ∘ ybeRight r y = ybeRight r y ∘ (ybeRight r x ∘ g)

lemma isQuasiRightNondegenerate_def (r : X × X → X × X) :
    IsQuasiRightNondegenerate r = (∀ x : X, ∃ g : X → X, IsCommInverse (ybeRight r x) g ∧
      ∀ y : X, (ybeRight r x ∘ g) ∘ ybeRight r y = ybeRight r y ∘ (ybeRight r x ∘ g)) := (rfl)

@[simp, grind =] lemma isQuasiRightNondegenerate_iff (r : X × X → X × X) :
    IsQuasiRightNondegenerate r ↔ ∀ x : X, ∃ g : X → X, IsCommInverse (ybeRight r x) g ∧
      ∀ y : X, (ybeRight r x ∘ g) ∘ ybeRight r y = ybeRight r y ∘ (ybeRight r x ∘ g) := Iff.rfl

/-- A map $r : X \times X \to X \times X$ is **quasi-non-degenerate** if it is both
quasi-left non-degenerate and quasi-right non-degenerate. -/
def IsQuasiNondegenerate (r : X × X → X × X) : Prop :=
  IsQuasiLeftNondegenerate r ∧ IsQuasiRightNondegenerate r

lemma isQuasiNondegenerate_def (r : X × X → X × X) :
    IsQuasiNondegenerate r = (IsQuasiLeftNondegenerate r ∧ IsQuasiRightNondegenerate r) := (rfl)

@[simp, grind =] lemma isQuasiNondegenerate_iff (r : X × X → X × X) :
    IsQuasiNondegenerate r ↔ IsQuasiLeftNondegenerate r ∧ IsQuasiRightNondegenerate r := Iff.rfl

/-- Uniqueness of the commuting inverse of $\lambda_x$ in a quasi-left non-degenerate map. -/
theorem isQuasiLeftNondegenerate_unique {r : X × X → X × X}
    (h : IsQuasiLeftNondegenerate r) (x : X) :
    ∃! f : X → X, IsCommInverse (ybeLeft r x) f ∧
      ∀ y : X, (ybeLeft r x ∘ f) ∘ ybeLeft r y = ybeLeft r y ∘ (ybeLeft r x ∘ f) := by
  obtain ⟨f, hinv, hcomm⟩ := h x
  exact ⟨f, ⟨hinv, hcomm⟩, fun _ ⟨hinv', _⟩ ↦ (hinv.unique hinv').symm⟩

/-- Uniqueness of the commuting inverse of $\rho_x$ in a quasi-right non-degenerate map. -/
theorem isQuasiRightNondegenerate_unique {r : X × X → X × X}
    (h : IsQuasiRightNondegenerate r) (x : X) :
    ∃! g : X → X, IsCommInverse (ybeRight r x) g ∧
      ∀ y : X, (ybeRight r x ∘ g) ∘ ybeRight r y = ybeRight r y ∘ (ybeRight r x ∘ g) := by
  obtain ⟨g, hinv, hcomm⟩ := h x
  exact ⟨g, ⟨hinv, hcomm⟩, fun _ ⟨hinv', _⟩ ↦ (hinv.unique hinv').symm⟩

/-- Any map whose left component maps $\lambda_x$ are all bijective is quasi-left
non-degenerate. -/
theorem isQuasiLeftNondegenerate_of_forall_bijective {r : X × X → X × X}
    (h : ∀ x : X, Function.Bijective (ybeLeft r x)) : IsQuasiLeftNondegenerate r := fun x ↦
  ⟨(Equiv.ofBijective _ (h x)).symm, isCommInverse_of_bijective (h x), fun _ ↦ by
    have he : ybeLeft r x ∘ (Equiv.ofBijective _ (h x)).symm = id :=
      funext fun y ↦ (Equiv.ofBijective _ (h x)).apply_symm_apply y
    rw [he, Function.id_comp]; rfl⟩

/-- Any map whose right component maps $\rho_y$ are all bijective is quasi-right
non-degenerate. -/
theorem isQuasiRightNondegenerate_of_forall_bijective {r : X × X → X × X}
    (h : ∀ y : X, Function.Bijective (ybeRight r y)) : IsQuasiRightNondegenerate r := fun x ↦
  ⟨(Equiv.ofBijective _ (h x)).symm, isCommInverse_of_bijective (h x), fun _ ↦ by
    have he : ybeRight r x ∘ (Equiv.ofBijective _ (h x)).symm = id :=
      funext fun y ↦ (Equiv.ofBijective _ (h x)).apply_symm_apply y
    rw [he, Function.id_comp]; rfl⟩

/-- Left-right non-degeneracy implies quasi-left non-degeneracy. -/
theorem IsLeftRightNondegenerate.isQuasiLeftNondegenerate {r : X × X → X × X}
    (h : IsLeftRightNondegenerate r) : IsQuasiLeftNondegenerate r :=
  isQuasiLeftNondegenerate_of_forall_bijective h.1

/-- Left-right non-degeneracy implies quasi-right non-degeneracy. -/
theorem IsLeftRightNondegenerate.isQuasiRightNondegenerate {r : X × X → X × X}
    (h : IsLeftRightNondegenerate r) : IsQuasiRightNondegenerate r :=
  isQuasiRightNondegenerate_of_forall_bijective h.2

/-- Every left-right non-degenerate map is quasi-non-degenerate. -/
theorem IsLeftRightNondegenerate.isQuasiNondegenerate {r : X × X → X × X}
    (h : IsLeftRightNondegenerate r) : IsQuasiNondegenerate r :=
  ⟨h.isQuasiLeftNondegenerate, h.isQuasiRightNondegenerate⟩

/-- Every non-degenerate set-theoretic Yang--Baxter solution is quasi-non-degenerate. -/
theorem IsNondegenerateYBESolution.isQuasiNondegenerate {r : X × X → X × X}
    (h : IsNondegenerateYBESolution r) : IsQuasiNondegenerate r :=
  ((isNondegenerateYBESolution_iff_and r).mp h).2.isQuasiNondegenerate

private lemma ybeLeft_conj_of_solEquiv {X' : Type*} {r : X × X → X × X}
    {r' : X' × X' → X' × X'} (e : SolEquiv r r') (x' : X') :
    ybeLeft r' x' = e ∘ ybeLeft r (SolEquiv.symm e x') ∘ SolEquiv.symm e :=
  funext fun y' ↦ by
    simpa only [ybeLeft_apply, Function.comp_apply, SolEquiv.apply_symm_apply] using
      congr_arg Prod.fst (e.map_pair (SolEquiv.symm e x') (SolEquiv.symm e y'))

private lemma ybeRight_conj_of_solEquiv {X' : Type*} {r : X × X → X × X}
    {r' : X' × X' → X' × X'} (e : SolEquiv r r') (x' : X') :
    ybeRight r' x' = e ∘ ybeRight r (SolEquiv.symm e x') ∘ SolEquiv.symm e :=
  funext fun y' ↦ by
    simpa only [ybeRight_apply, Function.comp_apply, SolEquiv.apply_symm_apply] using
      congr_arg Prod.snd (e.map_pair (SolEquiv.symm e y') (SolEquiv.symm e x'))

/-- Invariance of `YangBaxter.IsQuasiLeftNondegenerate` under `YangBaxter.SolEquiv`. -/
theorem IsQuasiLeftNondegenerate.solEquiv {X' : Type*} {r : X × X → X × X}
    {r' : X' × X' → X' × X'} (h : IsQuasiLeftNondegenerate r) (e : SolEquiv r r') :
    IsQuasiLeftNondegenerate r' := by
  intro x'; obtain ⟨f, hinv, hcomm⟩ := h (SolEquiv.symm e x')
  refine ⟨e ∘ f ∘ SolEquiv.symm e, ?_, fun y' ↦ funext fun z' ↦ ?_⟩
  · rw [ybeLeft_conj_of_solEquiv e x']; exact hinv.conj e.toEquiv
  · rw [ybeLeft_conj_of_solEquiv e x', ybeLeft_conj_of_solEquiv e y']
    simp only [Function.comp_apply, SolEquiv.symm_apply_apply]
    exact congrArg e (congr_fun (hcomm (SolEquiv.symm e y')) (SolEquiv.symm e z'))

/-- Invariance of `YangBaxter.IsQuasiRightNondegenerate` under `YangBaxter.SolEquiv`. -/
theorem IsQuasiRightNondegenerate.solEquiv {X' : Type*} {r : X × X → X × X}
    {r' : X' × X' → X' × X'} (h : IsQuasiRightNondegenerate r) (e : SolEquiv r r') :
    IsQuasiRightNondegenerate r' := by
  intro x'; obtain ⟨g, hinv, hcomm⟩ := h (SolEquiv.symm e x')
  refine ⟨e ∘ g ∘ SolEquiv.symm e, ?_, fun y' ↦ funext fun z' ↦ ?_⟩
  · rw [ybeRight_conj_of_solEquiv e x']; exact hinv.conj e.toEquiv
  · rw [ybeRight_conj_of_solEquiv e x', ybeRight_conj_of_solEquiv e y']
    simp only [Function.comp_apply, SolEquiv.symm_apply_apply]
    exact congrArg e (congr_fun (hcomm (SolEquiv.symm e y')) (SolEquiv.symm e z'))

/-- Invariance of `YangBaxter.IsQuasiNondegenerate` under `YangBaxter.SolEquiv`. -/
theorem IsQuasiNondegenerate.solEquiv {X' : Type*} {r : X × X → X × X}
    {r' : X' × X' → X' × X'} (h : IsQuasiNondegenerate r) (e : SolEquiv r r') :
    IsQuasiNondegenerate r' := ⟨h.1.solEquiv e, h.2.solEquiv e⟩

/-- Equivalence of `YangBaxter.IsQuasiLeftNondegenerate` across `YangBaxter.SolEquiv`. -/
theorem SolEquiv.isQuasiLeftNondegenerate_iff {X' : Type*} {r : X × X → X × X}
    {r' : X' × X' → X' × X'} (e : SolEquiv r r') :
    IsQuasiLeftNondegenerate r ↔ IsQuasiLeftNondegenerate r' :=
  ⟨fun h ↦ h.solEquiv e, fun h ↦ h.solEquiv (SolEquiv.symm e)⟩

/-- Equivalence of `YangBaxter.IsQuasiRightNondegenerate` across `YangBaxter.SolEquiv`. -/
theorem SolEquiv.isQuasiRightNondegenerate_iff {X' : Type*} {r : X × X → X × X}
    {r' : X' × X' → X' × X'} (e : SolEquiv r r') :
    IsQuasiRightNondegenerate r ↔ IsQuasiRightNondegenerate r' :=
  ⟨fun h ↦ h.solEquiv e, fun h ↦ h.solEquiv (SolEquiv.symm e)⟩

/-- Equivalence of `YangBaxter.IsQuasiNondegenerate` across `YangBaxter.SolEquiv`. -/
theorem SolEquiv.isQuasiNondegenerate_iff {X' : Type*} {r : X × X → X × X}
    {r' : X' × X' → X' × X'} (e : SolEquiv r r') :
    IsQuasiNondegenerate r ↔ IsQuasiNondegenerate r' :=
  ⟨fun h ↦ h.solEquiv e, fun h ↦ h.solEquiv (SolEquiv.symm e)⟩

/-- Any idempotent map $f : X \to X$ ($f \circ f = f$) induces a set-theoretic Yang--Baxter
solution $r(x, y) = (f(y), f(x))$. -/
theorem isYBESolution_swap_comp_idempotent {f : X → X} (hf : f ∘ f = f) :
    IsYBESolution (fun p : X × X ↦ (f p.2, f p.1)) := by
  have hff : ∀ x : X, f (f x) = f x := fun x ↦ congr_fun hf x
  exact (isYBESolution_iff_forall _).mpr fun _ _ _ ↦ by simp only [map12_apply, map23_apply, hff]

/-- The twisted idempotent solution $r(x, y) = (f(y), f(x))$ satisfies $r^3 = r$ and is hence
quasi-bijective. -/
theorem isQuasiBijective_swap_comp_idempotent {f : X → X} (hf : f ∘ f = f) :
    IsQuasiBijective (fun p : X × X ↦ (f p.2, f p.1)) :=
  (isYBESolution_swap_comp_idempotent hf).isQuasiBijective_of_cube_eq
    (funext fun ⟨x, y⟩ ↦ by
      have hff : ∀ z, f (f z) = f z := fun z ↦ congr_fun hf z
      simp only [Function.comp_apply, hff])

/-- The twisted idempotent solution $r(x, y) = (f(y), f(x))$ is quasi-non-degenerate. -/
theorem isQuasiNondegenerate_swap_comp_idempotent {f : X → X} (hf : f ∘ f = f) :
    IsQuasiNondegenerate (fun p : X × X ↦ (f p.2, f p.1)) := by
  have hinv : IsCommInverse f f := isCommInverse_of_cube_eq (by rw [hf, hf])
  have hl : ∀ x : X, ybeLeft (fun p : X × X ↦ (f p.2, f p.1)) x = f := fun x ↦
    funext fun y ↦ ybeLeft_apply _ x y
  have hr : ∀ y : X, ybeRight (fun p : X × X ↦ (f p.2, f p.1)) y = f := fun y ↦
    funext fun x ↦ ybeRight_apply _ y x
  refine ⟨fun x ↦ ⟨f, ?_, fun y ↦ ?_⟩, fun x ↦ ⟨f, ?_, fun y ↦ ?_⟩⟩ <;>
    simp only [hl, hr, hinv, hf]

/-- Nontrivial witness of a quasi-bijective, quasi-non-degenerate set-theoretic Yang--Baxter
solution on `Fin 3` that is neither bijective nor left-right non-degenerate and satisfies
$r \circ r \neq r$. -/
theorem exists_nontrivial_isQuasiBijective_isQuasiNondegenerate_not_bijective :
    ∃ (X : Type) (r : X × X → X × X),
      Nontrivial X ∧ IsYBESolution r ∧ IsQuasiBijective r ∧ IsQuasiNondegenerate r ∧
        ¬ Function.Bijective r ∧ ¬ IsLeftRightNondegenerate r ∧ r ∘ r ≠ r := by
  let f : Fin 3 → Fin 3 := fun x ↦ x ⊓ 1
  have hf : f ∘ f = f := funext (by decide)
  let r : Fin 3 × Fin 3 → Fin 3 × Fin 3 := fun p ↦ (f p.2, f p.1)
  refine ⟨Fin 3, r, inferInstance, isYBESolution_swap_comp_idempotent hf,
    isQuasiBijective_swap_comp_idempotent hf,
    isQuasiNondegenerate_swap_comp_idempotent hf, ?_, ?_, ?_⟩
  · intro hbij
    exact absurd (hbij.1 (by decide : r ((1 : Fin 3), (0 : Fin 3)) = r (2, 0))) (by decide)
  · intro hlr
    exact absurd ((hlr.1 0).1 (by decide : ybeLeft r 0 (1 : Fin 3) = ybeLeft r 0 2)) (by decide)
  · intro hrr; exact absurd (congr_fun hrr (0, 1)) (by decide)

/-- Witness of a quasi-bijective set-theoretic Yang--Baxter solution on `Bool` that is
quasi-right non-degenerate yet not quasi-left non-degenerate. -/
theorem exists_nontrivial_isYBESolution_isQuasiBijective_not_isQuasiNondegenerate :
    ∃ (X : Type) (r : X × X → X × X),
      Nontrivial X ∧ IsYBESolution r ∧ IsQuasiBijective r ∧
        IsQuasiRightNondegenerate r ∧ ¬ IsQuasiLeftNondegenerate r ∧
        ¬ IsQuasiNondegenerate r := by
  let r : Bool × Bool → Bool × Bool := fun p ↦ (p.1, p.1)
  have hr : IsYBESolution r := (isYBESolution_iff_forall r).mpr fun _ _ _ ↦ rfl
  have hnot_left : ¬ IsQuasiLeftNondegenerate r := fun h ↦ by
    obtain ⟨f, _, hcomm⟩ := h false
    have h0 := congr_fun (hcomm true) false
    simp only [Function.comp_apply, ybeLeft_apply, r] at h0; exact Bool.noConfusion h0
  exact ⟨Bool, r, inferInstance, hr, hr.isQuasiBijective_of_cube_eq rfl,
    isQuasiRightNondegenerate_of_forall_bijective fun _ ↦ Function.bijective_id,
    hnot_left, fun h ↦ hnot_left h.1⟩

/-- Witness of a set-theoretic Yang--Baxter solution on `Bool` that is quasi-left
non-degenerate yet not quasi-right non-degenerate. -/
theorem exists_nontrivial_isQuasiLeftNondegenerate_not_isQuasiRightNondegenerate :
    ∃ (X : Type) (r : X × X → X × X),
      Nontrivial X ∧ IsYBESolution r ∧ IsQuasiLeftNondegenerate r ∧
        ¬ IsQuasiRightNondegenerate r := by
  let r : Bool × Bool → Bool × Bool := fun p ↦ (p.2, p.2)
  have hr : IsYBESolution r := (isYBESolution_iff_forall r).mpr fun _ _ _ ↦ rfl
  have hnot_right : ¬ IsQuasiRightNondegenerate r := fun h ↦ by
    obtain ⟨g, _, hcomm⟩ := h false
    have h0 := congr_fun (hcomm true) false
    simp only [Function.comp_apply, ybeRight_apply, r] at h0; exact Bool.noConfusion h0
  exact ⟨Bool, r, inferInstance, hr,
    isQuasiLeftNondegenerate_of_forall_bijective fun _ ↦ Function.bijective_id, hnot_right⟩

/-- Witness of a set-theoretic Yang--Baxter solution on `ℕ` that is neither quasi-bijective
nor quasi-left nor quasi-right non-degenerate. -/
theorem exists_nontrivial_isYBESolution_not_isQuasiBijective :
    ∃ (X : Type) (r : X × X → X × X),
      Nontrivial X ∧ IsYBESolution r ∧ ¬ IsQuasiBijective r ∧
        ¬ IsQuasiLeftNondegenerate r ∧ ¬ IsQuasiRightNondegenerate r := by
  let r : ℕ × ℕ → ℕ × ℕ := fun p ↦ (p.2 + 1, p.1 + 1)
  have hr : IsYBESolution r := (isYBESolution_iff_forall r).mpr fun _ _ _ ↦ by
    simp only [map12_apply, map23_apply, r]
  refine ⟨ℕ, r, inferInstance, hr, ?_, ?_, ?_⟩
  · intro ⟨_, _, hinv⟩
    obtain ⟨⟨a, b⟩, hab⟩ := hinv.range_comp_self (0, 0)
    have h1 := congr_arg Prod.fst hab; simp only [r] at h1; omega
  · intro h; obtain ⟨_, hinv, _⟩ := h 0; obtain ⟨y, hy⟩ := hinv.range_comp_self 0
    simp only [ybeLeft_apply, r] at hy; omega
  · intro h; obtain ⟨_, hinv, _⟩ := h 0; obtain ⟨x, hx⟩ := hinv.range_comp_self 0
    simp only [ybeRight_apply, r] at hx; omega

end QuasiNondegenerate

/-! ### Section 3: Matched Product of Set-Theoretic Solutions -/

section MatchedProduct
section MatchedProductAPI
variable {S T : Type*} (rS : S × S → S × S) (rT : T × T → T × T)
  (α : T → Equiv.Perm S) (β : S → Equiv.Perm T)

/-- Compatibility system for the matched product of two set-theoretic Yang--Baxter solutions
$(S, r_S)$ and $(T, r_T)$ coupled by permutation families $\alpha : T \to \mathrm{Perm}(S)$
and $\beta : S \to \mathrm{Perm}(T)$. -/
def MatchedProductSolSystem : Prop :=
  (∀ u v : T, α u * α v = α (ybeLeft rT u v) * α (ybeRight rT v u)) ∧
  (∀ a b : S, β a * β b = β (ybeLeft rS a b) * β (ybeRight rS b a)) ∧
  (∀ (a b : S) (u : T), ybeRight rS ((α u).symm b) ((α (β a u)).symm a) =
    (α (β (ybeRight rS b a) ((β b).symm u))).symm (ybeRight rS b a)) ∧
  (∀ (a : S) (u v : T), ybeRight rT ((β a).symm v) ((β (α u a)).symm u) =
    (β (α (ybeRight rT v u) ((α v).symm a))).symm (ybeRight rT v u)) ∧
  (∀ (a : S) (u : T), ybeLeft rS a ∘ α ((β a).symm u) = α u ∘ ybeLeft rS ((α u).symm a)) ∧
  (∀ (a : S) (u : T), ybeLeft rT u ∘ β ((α u).symm a) = β a ∘ ybeLeft rT ((β a).symm u))

lemma matchedProductSolSystem_def :
    MatchedProductSolSystem rS rT α β =
      ((∀ u v : T, α u * α v = α (ybeLeft rT u v) * α (ybeRight rT v u)) ∧
       (∀ a b : S, β a * β b = β (ybeLeft rS a b) * β (ybeRight rS b a)) ∧
       (∀ (a b : S) (u : T), ybeRight rS ((α u).symm b) ((α (β a u)).symm a) =
         (α (β (ybeRight rS b a) ((β b).symm u))).symm (ybeRight rS b a)) ∧
       (∀ (a : S) (u v : T), ybeRight rT ((β a).symm v) ((β (α u a)).symm u) =
         (β (α (ybeRight rT v u) ((α v).symm a))).symm (ybeRight rT v u)) ∧
       (∀ (a : S) (u : T), ybeLeft rS a ∘ α ((β a).symm u) = α u ∘ ybeLeft rS ((α u).symm a)) ∧
       (∀ (a : S) (u : T),
         ybeLeft rT u ∘ β ((α u).symm a) = β a ∘ ybeLeft rT ((β a).symm u))) := (rfl)

@[simp, grind =] lemma matchedProductSolSystem_iff :
    MatchedProductSolSystem rS rT α β ↔
      (∀ u v : T, α u * α v = α (ybeLeft rT u v) * α (ybeRight rT v u)) ∧
      (∀ a b : S, β a * β b = β (ybeLeft rS a b) * β (ybeRight rS b a)) ∧
      (∀ (a b : S) (u : T), ybeRight rS ((α u).symm b) ((α (β a u)).symm a) =
        (α (β (ybeRight rS b a) ((β b).symm u))).symm (ybeRight rS b a)) ∧
      (∀ (a : S) (u v : T), ybeRight rT ((β a).symm v) ((β (α u a)).symm u) =
        (β (α (ybeRight rT v u) ((α v).symm a))).symm (ybeRight rT v u)) ∧
      (∀ (a : S) (u : T), ybeLeft rS a ∘ α ((β a).symm u) = α u ∘ ybeLeft rS ((α u).symm a)) ∧
      (∀ (a : S) (u : T),
        ybeLeft rT u ∘ β ((α u).symm a) = β a ∘ ybeLeft rT ((β a).symm u)) := Iff.rfl

/-- The matched product map $r_S \bowtie r_T$ on $(S \times T) \times (S \times T)$
associated to $(r_S, r_T, \alpha, \beta)$. -/
def matchedProductSol : (S × T) × (S × T) → (S × T) × (S × T) := fun p ↦
  let a := p.1.1; let u := p.1.2; let b := p.2.1; let v := p.2.2
  let a' := (α u).symm a; let u' := (β a).symm u
  let A := α u (ybeLeft rS a' b); let U := β a (ybeLeft rT u' v)
  let A' := (α U).symm A; let U' := (β A).symm U
  ((A, U), ((α U').symm (ybeRight rS (α u' b) a), (β A').symm (ybeRight rT (β a' v) u)))

lemma matchedProductSol_def (a b : S) (u v : T) :
    matchedProductSol rS rT α β ((a, u), (b, v)) =
      (let a' := (α u).symm a; let u' := (β a).symm u
       let A := α u (ybeLeft rS a' b); let U := β a (ybeLeft rT u' v)
       let A' := (α U).symm A; let U' := (β A).symm U
       ((A, U),
        ((α U').symm (ybeRight rS (α u' b) a), (β A').symm (ybeRight rT (β a' v) u)))) := (rfl)

@[simp, grind =] lemma matchedProductSol_apply (a b : S) (u v : T) :
    matchedProductSol rS rT α β ((a, u), (b, v)) =
      ((α u (ybeLeft rS ((α u).symm a) b), β a (ybeLeft rT ((β a).symm u) v)),
       ((α ((β (α u (ybeLeft rS ((α u).symm a) b))).symm
          (β a (ybeLeft rT ((β a).symm u) v)))).symm (ybeRight rS (α ((β a).symm u) b) a),
        (β ((α (β a (ybeLeft rT ((β a).symm u) v))).symm
          (α u (ybeLeft rS ((α u).symm a) b)))).symm
          (ybeRight rT (β ((α u).symm a) v) u))) := (rfl)

/-- Explicit formula for `ybeLeft (matchedProductSol rS rT α β)`. -/
lemma ybeLeft_matchedProductSol (a b : S) (u v : T) :
    ybeLeft (matchedProductSol rS rT α β) (a, u) (b, v) =
      (α u (ybeLeft rS ((α u).symm a) b), β a (ybeLeft rT ((β a).symm u) v)) := (rfl)

/-- Explicit formula for `ybeRight (matchedProductSol rS rT α β)`. -/
lemma ybeRight_matchedProductSol (a b : S) (u v : T) :
    ybeRight (matchedProductSol rS rT α β) (b, v) (a, u) =
      ((α ((β (α u (ybeLeft rS ((α u).symm a) b))).symm
          (β a (ybeLeft rT ((β a).symm u) v)))).symm (ybeRight rS (α ((β a).symm u) b) a),
       (β ((α (β a (ybeLeft rT ((β a).symm u) v))).symm
          (α u (ybeLeft rS ((α u).symm a) b)))).symm
         (ybeRight rT (β ((α u).symm a) v) u)) := (rfl)

/-- Coordinate swap gives a `YangBaxter.SolEquiv` between `matchedProductSol rS rT α β` and
`matchedProductSol rT rS β α`. -/
def matchedProductSolSwapEquiv :
    SolEquiv (matchedProductSol rS rT α β) (matchedProductSol rT rS β α) where
  toEquiv := Equiv.prodComm S T
  map_sol := fun ⟨_, _⟩ ⟨_, _⟩ ↦ (rfl)

@[simp, grind =] lemma matchedProductSolSwapEquiv_apply (a : S) (u : T) :
    matchedProductSolSwapEquiv rS rT α β (a, u) = (u, a) := (rfl)

end MatchedProductAPI

section MatchedProductProjections
variable {S T : Type*} {rS : S × S → S × S} {rT : T × T → T × T}
  {α : T → Equiv.Perm S} {β : S → Equiv.Perm T}

/-- Multiplicative compatibility of $\alpha$ with the solution $r_T$. -/
lemma MatchedProductSolSystem.s1 (h : MatchedProductSolSystem rS rT α β) :
    ∀ u v : T, α u * α v = α (ybeLeft rT u v) * α (ybeRight rT v u) := h.1

/-- Multiplicative compatibility of $\beta$ with the solution $r_S$. -/
lemma MatchedProductSolSystem.s2 (h : MatchedProductSolSystem rS rT α β) :
    ∀ a b : S, β a * β b = β (ybeLeft rS a b) * β (ybeRight rS b a) := h.2.1

/-- Right-component equivariance on $S$. -/
lemma MatchedProductSolSystem.s3 (h : MatchedProductSolSystem rS rT α β) :
    ∀ (a b : S) (u : T), ybeRight rS ((α u).symm b) ((α (β a u)).symm a) =
      (α (β (ybeRight rS b a) ((β b).symm u))).symm (ybeRight rS b a) := h.2.2.1

/-- Right-component equivariance on $T$. -/
lemma MatchedProductSolSystem.s4 (h : MatchedProductSolSystem rS rT α β) :
    ∀ (a : S) (u v : T), ybeRight rT ((β a).symm v) ((β (α u a)).symm u) =
      (β (α (ybeRight rT v u) ((α v).symm a))).symm (ybeRight rT v u) := h.2.2.2.1

/-- Left-component equivariance on $S$. -/
lemma MatchedProductSolSystem.s5 (h : MatchedProductSolSystem rS rT α β) :
    ∀ (a : S) (u : T),
      ybeLeft rS a ∘ α ((β a).symm u) = α u ∘ ybeLeft rS ((α u).symm a) := h.2.2.2.2.1

/-- Left-component equivariance on $T$. -/
lemma MatchedProductSolSystem.s6 (h : MatchedProductSolSystem rS rT α β) :
    ∀ (a : S) (u : T),
      ybeLeft rT u ∘ β ((α u).symm a) = β a ∘ ybeLeft rT ((β a).symm u) := h.2.2.2.2.2

/-- Swapping the factors $(S, r_S, \alpha)$ and $(T, r_T, \beta)$ preserves
`YangBaxter.MatchedProductSolSystem`. -/
theorem MatchedProductSolSystem.symm (h : MatchedProductSolSystem rS rT α β) :
    MatchedProductSolSystem rT rS β α :=
  ⟨h.s2, h.s1, fun u v a ↦ h.s4 a u v, fun a u v ↦ h.s3 u v a,
   fun u a ↦ h.s6 a u, fun u a ↦ h.s5 a u⟩

end MatchedProductProjections

/-- Trivial permutation actions $\alpha \equiv 1$ and $\beta \equiv 1$ satisfy
`YangBaxter.MatchedProductSolSystem`. -/
theorem matchedProductSolSystem_trivial {S T : Type*}
    (rS : S × S → S × S) (rT : T × T → T × T) :
    MatchedProductSolSystem rS rT (fun _ ↦ 1) (fun _ ↦ 1) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Under trivial permutation actions $\alpha \equiv 1$ and $\beta \equiv 1$, the matched
product reduces to the direct product `YangBaxter.prodSol`. -/
theorem matchedProductSol_trivial_eq_prodSol {S T : Type*}
    (rS : S × S → S × S) (rT : T × T → T × T) :
    matchedProductSol rS rT (fun _ ↦ 1) (fun _ ↦ 1) = prodSol rS rT :=
  funext fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ (rfl)

section MatchedProductProof

private lemma ybe_braid_eq₁ {X : Type*} {r : X × X → X × X} (hr : IsYBESolution r) (x y z : X) :
    ybeLeft r (ybeLeft r x y) (ybeLeft r (ybeRight r y x) z) =
      ybeLeft r x (ybeLeft r y z) := by
  simpa only [map12_apply, map23_apply, ybeLeft_apply, ybeRight_apply] using
    congr_arg Prod.fst ((isYBESolution_iff_forall r).mp hr x y z)

private lemma ybe_braid_eq₂ {X : Type*} {r : X × X → X × X} (hr : IsYBESolution r) (x y z : X) :
    ybeRight r (ybeLeft r (ybeRight r y x) z) (ybeLeft r x y) =
      ybeLeft r (ybeRight r (ybeLeft r y z) x) (ybeRight r z y) := by
  simpa only [map12_apply, map23_apply, ybeLeft_apply, ybeRight_apply] using
    congr_arg (fun t : X × X × X ↦ t.2.1) ((isYBESolution_iff_forall r).mp hr x y z)

private lemma ybe_braid_eq₃ {X : Type*} {r : X × X → X × X} (hr : IsYBESolution r) (x y z : X) :
    ybeRight r z (ybeRight r y x) =
      ybeRight r (ybeRight r z y) (ybeRight r (ybeLeft r y z) x) := by
  simpa only [map12_apply, map23_apply, ybeLeft_apply, ybeRight_apply] using
    congr_arg (fun t : X × X × X ↦ t.2.2) ((isYBESolution_iff_forall r).mp hr x y z)

private lemma isYBESolution_of_ybe_braid {X : Type*} {r : X × X → X × X}
    (h1 : ∀ x y z, ybeLeft r (ybeLeft r x y) (ybeLeft r (ybeRight r y x) z) =
      ybeLeft r x (ybeLeft r y z))
    (h2 : ∀ x y z, ybeRight r (ybeLeft r (ybeRight r y x) z) (ybeLeft r x y) =
      ybeLeft r (ybeRight r (ybeLeft r y z) x) (ybeRight r z y))
    (h3 : ∀ x y z, ybeRight r z (ybeRight r y x) =
      ybeRight r (ybeRight r z y) (ybeRight r (ybeLeft r y z) x)) : IsYBESolution r :=
  (isYBESolution_iff_forall r).mpr fun x y z ↦
    Prod.ext (h1 x y z) (Prod.ext (h2 x y z) (h3 x y z))

variable {S T : Type*} {rS : S × S → S × S} {rT : T × T → T × T}
  {α : T → Equiv.Perm S} {β : S → Equiv.Perm T}

private lemma mp_ybeLeft_fst (h : MatchedProductSolSystem rS rT α β) (a b : S) (u v : T) :
    (ybeLeft (matchedProductSol rS rT α β) (a, u) (b, v)).1 =
      ybeLeft rS a (α ((β a).symm u) b) := by
  rw [ybeLeft_matchedProductSol]; exact (congr_fun (h.s5 a u) b).symm

private lemma mp_s1_inv_mul (h : MatchedProductSolSystem rS rT α β) (u v : T) :
    (α (ybeLeft rT u v))⁻¹ * α u = α (ybeRight rT v u) * (α v)⁻¹ := by
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h.s1 u v, mul_assoc, mul_inv_cancel, mul_one]

private lemma mp_s2_inv_mul (h : MatchedProductSolSystem rS rT α β) (a b : S) :
    (β (ybeLeft rS a b))⁻¹ * β a = β (ybeRight rS b a) * (β b)⁻¹ :=
  mp_s1_inv_mul h.symm a b

private lemma mp_s3_bridge (h : MatchedProductSolSystem rS rT α β) (b₁ c₁ : S) (u' : T) :
    α ((β (ybeLeft rS b₁ (α ((β b₁).symm u') c₁))).symm u') (ybeRight rS c₁ ((α u').symm b₁)) =
      ybeRight rS (α ((β b₁).symm u') c₁) b₁ := by
  let u₂ := (β b₁).symm u'; let b₀ := α u₂ c₁; let B := ybeLeft rS b₁ b₀
  have hs3 := h.s3 b₁ b₀ u₂
  have h1 : (α u₂).symm b₀ = c₁ := (α u₂).symm_apply_apply _
  have h2 : β b₁ u₂ = u' := (β b₁).apply_symm_apply u'
  have h4 : β (ybeRight rS b₀ b₁) ((β b₀).symm u₂) = (β B).symm u' := by
    have happ := Equiv.Perm.ext_iff.mp (mp_s2_inv_mul h b₁ b₀) u₂
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def] at happ
    change (β B).symm (β b₁ u₂) = _ at happ; rw [h2] at happ; exact happ.symm
  rw [h1, h2, h4] at hs3; rw [hs3, (α ((β B).symm u')).apply_symm_apply]

private lemma mp_s3_step_inv (h : MatchedProductSolSystem rS rT α β) (X c₁ : S) (U' : T) :
    ybeRight rS c₁ ((α U').symm X) =
      (α ((β (α U' (ybeLeft rS ((α U').symm X) c₁))).symm U')).symm
        (ybeRight rS (α ((β X).symm U') c₁) X) := by
  let u₁ := (β X).symm U'; let b₀ := α u₁ c₁
  let A₂ := α U' (ybeLeft rS ((α U').symm X) c₁)
  have hs3 := h.s3 X b₀ u₁
  have h1 : (α u₁).symm b₀ = c₁ := (α u₁).symm_apply_apply _
  have h2 : β X u₁ = U' := (β X).apply_symm_apply U'
  have hA₂ : A₂ = ybeLeft rS X b₀ :=
    (congr_fun (h.s5 X U') c₁).symm
  have h4 : β (ybeRight rS b₀ X) ((β b₀).symm u₁) = (β A₂).symm U' := by
    have happ := Equiv.Perm.ext_iff.mp (mp_s2_inv_mul h X b₀) u₁
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, ← hA₂] at happ
    change (β A₂).symm (β X u₁) = _ at happ; rw [h2] at happ; exact happ.symm
  rw [h1, h2, h4] at hs3; exact hs3

private lemma mp_step_fst (h : MatchedProductSolSystem rS rT α β) (a b : S) (u v : T) :
    α ((β (ybeLeft (matchedProductSol rS rT α β) (a, u) (b, v)).1).symm
        (ybeLeft (matchedProductSol rS rT α β) (a, u) (b, v)).2)
        (ybeRight (matchedProductSol rS rT α β) (b, v) (a, u)).1 =
      ybeRight rS (α ((β a).symm u) b) a ∧
      (β (ybeRight rS (α ((β a).symm u) b) a)).symm
        ((β (ybeLeft (matchedProductSol rS rT α β) (a, u) (b, v)).1).symm
          (ybeLeft (matchedProductSol rS rT α β) (a, u) (b, v)).2) =
        (β (α ((β a).symm u) b)).symm (ybeLeft rT ((β a).symm u) v) ∧
      (β (ybeRight (matchedProductSol rS rT α β) (b, v) (a, u)).1).symm
        (ybeRight (matchedProductSol rS rT α β) (b, v) (a, u)).2 =
        ybeRight rT ((β b).symm v) ((β (α ((β a).symm u) b)).symm ((β a).symm u)) ∧
      α ((β (ybeRight rS (α ((β a).symm u) b) a)).symm
          ((β (ybeLeft (matchedProductSol rS rT α β) (a, u) (b, v)).1).symm
            (ybeLeft (matchedProductSol rS rT α β) (a, u) (b, v)).2)) *
        α ((β (ybeRight (matchedProductSol rS rT α β) (b, v) (a, u)).1).symm
          (ybeRight (matchedProductSol rS rT α β) (b, v) (a, u)).2) =
        α ((β (α ((β a).symm u) b)).symm ((β a).symm u)) * α ((β b).symm v) := by
  let r := matchedProductSol rS rT α β
  let A := (ybeLeft r (a, u) (b, v)).1; let U := (ybeLeft r (a, u) (b, v)).2
  let B := (ybeRight r (b, v) (a, u)).1; let V := (ybeRight r (b, v) (a, u)).2
  let u' := (β a).symm u; let b₁ := α u' b; let X := ybeRight rS b₁ a; let U' := (β A).symm U
  have hA : A = ybeLeft rS a b₁ := mp_ybeLeft_fst h a b u v
  have hU_eq : U = β a (ybeLeft rT u' v) := by dsimp only [U, r]; rw [ybeLeft_matchedProductSol]
  have hU_s6 : U = ybeLeft rT u (β ((α u).symm a) v) := by
    rw [hU_eq]; exact (congr_fun (h.s6 a u) v).symm
  have hB_def : B = (α U').symm X := by
    dsimp only [B, U', A, U, X, b₁, u', r]
    rw [ybeRight_matchedProductSol, ybeLeft_matchedProductSol]
  have hV_def : V = (β ((α U).symm A)).symm (ybeRight rT (β ((α u).symm a) v) u) := by
    dsimp only [V, A, U, r]; rw [ybeRight_matchedProductSol, ybeLeft_matchedProductSol]
  have hUX : α U' B = X := by rw [hB_def]; exact (α U').apply_symm_apply X
  have hβX : (β X).symm U' = (β b₁).symm (ybeLeft rT u' v) := by
    have hinv := mp_s2_inv_mul h a b₁; rw [← hA] at hinv
    have happ := Equiv.Perm.ext_iff.mp hinv (ybeLeft rT u' v)
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, ← hU_eq] at happ
    change U' = β X ((β b₁).symm (ybeLeft rT u' v)) at happ
    rw [happ, (β X).symm_apply_apply]
  have hB_alt : B = ybeRight rS ((α (ybeLeft rT u' v)).symm b₁) ((α U).symm a) := by
    have hs3 := h.s3 a b₁ (ybeLeft rT u' v); rw [← hU_eq] at hs3
    have hU' : U' = β X ((β b₁).symm (ybeLeft rT u' v)) := by
      rw [← hβX]; exact ((β X).apply_symm_apply U').symm
    change _ = (α (β X ((β b₁).symm (ybeLeft rT u' v)))).symm X at hs3
    rw [← hU'] at hs3; rw [hs3, hB_def]
  have hA'_alt : (α U).symm A = ybeLeft rS ((α U).symm a) ((α (ybeLeft rT u' v)).symm b₁) := by
    have hs5 := congr_fun (h.s5 a U) ((α (ybeLeft rT u' v)).symm b₁)
    have hbu : (β a).symm U = ybeLeft rT u' v := by rw [hU_eq]; exact (β a).symm_apply_apply _
    simp only [Function.comp_apply, hbu, (α (ybeLeft rT u' v)).apply_symm_apply, ← hA] at hs5
    rw [hs5, (α U).symm_apply_apply]
  have hBV : (β B).symm V = (β ((α (ybeLeft rT u' v)).symm b₁)).symm
      ((β ((α U).symm a)).symm (ybeRight rT (β ((α u).symm a) v) u)) := by
    have hβAB : β ((α U).symm A) * β B =
        β ((α U).symm a) * β ((α (ybeLeft rT u' v)).symm b₁) := by
      rw [hA'_alt, hB_alt]; exact (h.s2 ((α U).symm a) ((α (ybeLeft rT u' v)).symm b₁)).symm
    have hmul := congr_arg Inv.inv hβAB; simp only [mul_inv_rev] at hmul
    have happ := Equiv.Perm.ext_iff.mp hmul (ybeRight rT (β ((α u).symm a) v) u)
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, ← hV_def] at happ; exact happ
  let a' := (α u).symm a; let w := ybeRight rT (β a' v) u
  have hα_s1 : (α U).symm a = α w ((α (β a' v)).symm a') := by
    have hinv := mp_s1_inv_mul h u (β a' v); rw [← hU_s6] at hinv
    have happ := Equiv.Perm.ext_iff.mp hinv a'
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def] at happ
    rwa [show (α u) a' = a from (α u).apply_symm_apply a] at happ
  have hβa''_w : (β ((α U).symm a)).symm w = ybeRight rT v u' := by
    have hs4 := h.s4 a' u (β a' v)
    rw [(β a').symm_apply_apply v, (α u).apply_symm_apply a, ← hα_s1] at hs4; exact hs4.symm
  have hα_b'' : (α (ybeLeft rT u' v)).symm b₁ = α (ybeRight rT v u') ((α v).symm b) := by
    have happ := Equiv.Perm.ext_iff.mp (mp_s1_inv_mul h u' v) b
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def] at happ; exact happ
  have hBV_final : (β B).symm V = ybeRight rT ((β b).symm v) ((β b₁).symm u') := by
    rw [hBV]; change (β ((α (ybeLeft rT u' v)).symm b₁)).symm ((β ((α U).symm a)).symm w) = _
    rw [hβa''_w, hα_b'']; exact (h.s4 b u' v).symm
  have hα_prod : α ((β X).symm U') * α ((β B).symm V) =
      α ((β b₁).symm u') * α ((β b).symm v) := by
    rw [hβX, hBV_final]
    have h6 := congr_fun (h.s6 b₁ u') ((β b).symm v)
    simp only [Function.comp_apply] at h6
    rw [show (α u').symm b₁ = b from (α u').symm_apply_apply b, (β b).apply_symm_apply] at h6
    rw [h6, (β b₁).symm_apply_apply]; exact (h.s1 ((β b₁).symm u') ((β b).symm v)).symm
  exact ⟨hUX, hβX, hBV_final, hα_prod⟩

private lemma mp_lhs_lift (h : MatchedProductSolSystem rS rT α β) (a b c : S) (u v w : T) :
    let r := matchedProductSol rS rT α β
    let AU := ybeLeft r (a, u) (b, v); let BV := ybeRight r (b, v) (a, u)
    let U' := (β AU.1).symm AU.2; let u' := (β a).symm u; let b₁ := α u' b
    α U' (ybeLeft r BV (c, w)).1 =
      ybeLeft rS (ybeRight rS b₁ a) (α ((β b₁).symm u') (α ((β b).symm v) c)) := by
  intro r AU BV U' u' b₁
  have hstep := mp_step_fst h a b u v
  have hs5 := congr_fun (h.s5 (ybeRight rS b₁ a) U') (α ((β BV.1).symm BV.2) c)
  have hUX' : (α U').symm (ybeRight rS b₁ a) = BV.1 := by
    rw [← hstep.1]; exact (α U').symm_apply_apply _
  simp only [Function.comp_apply, hUX'] at hs5
  have hαc := Equiv.Perm.ext_iff.mp hstep.2.2.2 c; simp only [Equiv.Perm.mul_apply] at hαc
  rw [mp_ybeLeft_fst h BV.1 c BV.2, ← hs5, hαc]

private lemma mp_rhs_lift (h : MatchedProductSolSystem rS rT α β) (a b c : S) (u v w : T) :
    let r := matchedProductSol rS rT α β
    let BVr := ybeLeft r (b, v) (c, w); let CWr := ybeRight r (c, w) (b, v)
    let AU2r := ybeLeft r (a, u) BVr; let BV1r := ybeRight r BVr (a, u)
    let u' := (β a).symm u; let b₁ := α u' b; let B1r := α u' BVr.1
    B1r = ybeLeft rS b₁ (α ((β b₁).symm u') (α ((β b).symm v) c)) ∧
      α ((β AU2r.1).symm AU2r.2) (ybeLeft r BV1r CWr).1 =
        ybeLeft rS (ybeRight rS B1r a)
          (α ((β B1r).symm u') (ybeRight rS (α ((β b).symm v) c) b)) := by
  intro r BVr CWr AU2r BV1r u' b₁ B1r
  have hBt : BVr.1 = ybeLeft rS b (α ((β b).symm v) c) := mp_ybeLeft_fst h b c v w
  have hB1r_eq : B1r = ybeLeft rS b₁ (α ((β b₁).symm u') (α ((β b).symm v) c)) := by
    have hs5' := congr_fun (h.s5 b₁ u') (α ((β b).symm v) c)
    simp only [Function.comp_apply] at hs5'
    rw [show (α u').symm b₁ = b from (α u').symm_apply_apply b] at hs5'
    dsimp only [B1r]; rw [hBt, ← hs5']
  have hstep2 := mp_step_fst h a BVr.1 u BVr.2
  have hVr' : α ((β BVr.1).symm BVr.2) CWr.1 = ybeRight rS (α ((β b).symm v) c) b := by
    dsimp only [CWr, BVr, r]; rw [ybeRight_matchedProductSol, ybeLeft_matchedProductSol]
    exact (α _).apply_symm_apply _
  have hs5'' := congr_fun (h.s5 (ybeRight rS B1r a) ((β AU2r.1).symm AU2r.2))
    (α ((β BV1r.1).symm BV1r.2) CWr.1)
  have hUY : (α ((β AU2r.1).symm AU2r.2)).symm (ybeRight rS B1r a) = BV1r.1 := by
    rw [← hstep2.1]; exact (α _).symm_apply_apply _
  simp only [Function.comp_apply, hUY] at hs5''
  have hαC := Equiv.Perm.ext_iff.mp hstep2.2.2.2 CWr.1; simp only [Equiv.Perm.mul_apply] at hαC
  refine ⟨hB1r_eq, ?_⟩
  rw [mp_ybeLeft_fst h BV1r.1 CWr.1 BV1r.2, ← hs5'', hαC, hVr']

private lemma matched_braid_eq₁_fst (hrS : IsYBESolution rS)
    (h : MatchedProductSolSystem rS rT α β) (x y z : S × T) :
    (ybeLeft (matchedProductSol rS rT α β)
      (ybeLeft (matchedProductSol rS rT α β) x y)
      (ybeLeft (matchedProductSol rS rT α β)
        (ybeRight (matchedProductSol rS rT α β) y x) z)).1 =
      (ybeLeft (matchedProductSol rS rT α β) x
        (ybeLeft (matchedProductSol rS rT α β) y z)).1 := by
  rcases x with ⟨a, u⟩; rcases y with ⟨b, v⟩; rcases z with ⟨c, w⟩
  let r := matchedProductSol rS rT α β; let u' := (β a).symm u; let b₁ := α u' b
  rw [mp_ybeLeft_fst h (ybeLeft r (a, u) (b, v)).1 _ (ybeLeft r (a, u) (b, v)).2,
    mp_lhs_lift h a b c u v w, mp_ybeLeft_fst h a (ybeLeft r (b, v) (c, w)).1 u,
    (mp_rhs_lift h a b c u v w).1, mp_ybeLeft_fst h a b u v]
  exact ybe_braid_eq₁ hrS a b₁ (α ((β b₁).symm u') (α ((β b).symm v) c))

private lemma matched_braid_eq₁ (hrS : IsYBESolution rS) (hrT : IsYBESolution rT)
    (h : MatchedProductSolSystem rS rT α β) (x y z : S × T) :
    let r := matchedProductSol rS rT α β
    ybeLeft r (ybeLeft r x y) (ybeLeft r (ybeRight r y x) z) =
      ybeLeft r x (ybeLeft r y z) :=
  Prod.ext (matched_braid_eq₁_fst hrS h x y z)
    (matched_braid_eq₁_fst hrT h.symm x.swap y.swap z.swap)

private lemma matched_braid_eq₂_fst (hrS : IsYBESolution rS) (hrT : IsYBESolution rT)
    (h : MatchedProductSolSystem rS rT α β) (x y z : S × T) :
    (ybeRight (matchedProductSol rS rT α β)
      (ybeLeft (matchedProductSol rS rT α β)
        (ybeRight (matchedProductSol rS rT α β) y x) z)
      (ybeLeft (matchedProductSol rS rT α β) x y)).1 =
      (ybeLeft (matchedProductSol rS rT α β)
        (ybeRight (matchedProductSol rS rT α β)
          (ybeLeft (matchedProductSol rS rT α β) y z) x)
        (ybeRight (matchedProductSol rS rT α β) z y)).1 := by
  rcases x with ⟨a, u⟩; rcases y with ⟨b, v⟩; rcases z with ⟨c, w⟩
  let r := matchedProductSol rS rT α β
  let AU := ybeLeft r (a, u) (b, v); let BV := ybeRight r (b, v) (a, u)
  let B₁V₁ := ybeLeft r BV (c, w); let B₂V₂ := ybeRight r B₁V₁ AU
  let BVr := ybeLeft r (b, v) (c, w); let CWr := ybeRight r (c, w) (b, v)
  let BV1r := ybeRight r BVr (a, u); let A₂U₂ := ybeLeft r AU B₁V₁
  let AU2r := ybeLeft r (a, u) BVr; let u' := (β a).symm u; let b₁ := α u' b
  let U'₂ := (β A₂U₂.1).symm A₂U₂.2; let U'1r := (β AU2r.1).symm AU2r.2
  have h1 : A₂U₂ = AU2r := matched_braid_eq₁ hrS hrT h (a, u) (b, v) (c, w)
  have hrhs_pair := mp_rhs_lift h a b c u v w
  have h_lhs : α U'₂ B₂V₂.1 =
      ybeRight rS (ybeLeft rS (ybeRight rS b₁ a)
        (α ((β b₁).symm u') (α ((β b).symm v) c))) AU.1 := by
    dsimp only [B₂V₂, U'₂, A₂U₂, r]; rw [ybeRight_matchedProductSol, ybeLeft_matchedProductSol]
    exact ((α _).apply_symm_apply _).trans
      (congrArg (fun q ↦ ybeRight rS q AU.1) (mp_lhs_lift h a b c u v w))
  have hs3_br : α ((β (α u' BVr.1)).symm u') (ybeRight rS (α ((β b).symm v) c) b) =
      ybeRight rS (α ((β b₁).symm u') (α ((β b).symm v) c)) b₁ := by
    have hb := mp_s3_bridge h b₁ (α ((β b).symm v) c) u'
    rw [← hrhs_pair.1, show (α u').symm b₁ = b from (α u').symm_apply_apply b] at hb; exact hb
  have hY₂ : α U'₂ B₂V₂.1 = α U'1r (ybeLeft r BV1r CWr).1 := by
    rw [h_lhs, hrhs_pair.2, hs3_br, mp_ybeLeft_fst h a b u v, hrhs_pair.1]
    exact ybe_braid_eq₂ hrS a b₁ (α ((β b₁).symm u') (α ((β b).symm v) c))
  rw [show U'₂ = U'1r from by dsimp only [U'₂, U'1r]; rw [h1]] at hY₂
  exact (α U'1r).injective hY₂

private lemma matched_braid_eq₂ (hrS : IsYBESolution rS) (hrT : IsYBESolution rT)
    (h : MatchedProductSolSystem rS rT α β) (x y z : S × T) :
    let r := matchedProductSol rS rT α β
    ybeRight r (ybeLeft r (ybeRight r y x) z) (ybeLeft r x y) =
      ybeLeft r (ybeRight r (ybeLeft r y z) x) (ybeRight r z y) :=
  Prod.ext (matched_braid_eq₂_fst hrS hrT h x y z)
    (matched_braid_eq₂_fst hrT hrS h.symm x.swap y.swap z.swap)

private lemma matched_braid_eq₃_fst (hrS : IsYBESolution rS) (hrT : IsYBESolution rT)
    (h : MatchedProductSolSystem rS rT α β) (x y z : S × T) :
    (ybeRight (matchedProductSol rS rT α β) z
      (ybeRight (matchedProductSol rS rT α β) y x)).1 =
      (ybeRight (matchedProductSol rS rT α β)
        (ybeRight (matchedProductSol rS rT α β) z y)
        (ybeRight (matchedProductSol rS rT α β)
          (ybeLeft (matchedProductSol rS rT α β) y z) x)).1 := by
  rcases x with ⟨a, u⟩; rcases y with ⟨b, v⟩; rcases z with ⟨c, w⟩
  let r := matchedProductSol rS rT α β
  let AU := ybeLeft r (a, u) (b, v); let BV := ybeRight r (b, v) (a, u)
  let B₁V₁ := ybeLeft r BV (c, w); let C₁W₁ := ybeRight r (c, w) BV
  let B₂V₂ := ybeRight r B₁V₁ AU; let A₂U₂ := ybeLeft r AU B₁V₁
  let BVr := ybeLeft r (b, v) (c, w); let CWr := ybeRight r (c, w) (b, v)
  let BV1r := ybeRight r BVr (a, u); let BV2r := ybeRight r CWr BV1r
  let AU2r := ybeLeft r (a, u) BVr; let BV2r' := ybeLeft r BV1r CWr
  have h1 : A₂U₂ = AU2r := matched_braid_eq₁ hrS hrT h (a, u) (b, v) (c, w)
  have h2 : B₂V₂ = BV2r' := matched_braid_eq₂ hrS hrT h (a, u) (b, v) (c, w)
  let u' := (β a).symm u; let b₁ := α u' b; let X := ybeRight rS b₁ a
  let U' := (β AU.1).symm AU.2; let v₁ := (β BV.1).symm BV.2
  let b₀ := α ((β b₁).symm u') (α ((β b).symm v) c)
  have hstep1 := mp_step_fst h a b u v
  have hb₀_eq := Equiv.Perm.ext_iff.mp hstep1.2.2.2 c; simp only [Equiv.Perm.mul_apply] at hb₀_eq
  let V'₁ := (β B₁V₁.1).symm B₁V₁.2; let t₁ := (β (α U' B₁V₁.1)).symm U'
  have hαV₁C₁ : α V'₁ C₁W₁.1 = ybeRight rS (α v₁ c) BV.1 := by
    dsimp only [C₁W₁, V'₁, B₁V₁, v₁, r]
    rw [ybeRight_matchedProductSol, ybeLeft_matchedProductSol]; exact (α _).apply_symm_apply _
  have hs3_lhs : ybeRight rS (α v₁ c) BV.1 = (α t₁).symm (ybeRight rS b₀ X) := by
    have hs := mp_s3_step_inv h X (α v₁ c) U'
    have hstep1_1 : α U' BV.1 = X := hstep1.1
    have hUX' : (α U').symm X = BV.1 := by rw [← hstep1_1]; exact (α U').symm_apply_apply _
    rw [hUX', ← mp_ybeLeft_fst h BV.1 c BV.2 w, hb₀_eq] at hs; exact hs
  let B1r := α u' BVr.1; let Y := ybeRight rS B1r a; let U'1r := (β AU2r.1).symm AU2r.2
  have hB1r_eq : B1r = ybeLeft rS b₁ b₀ := (mp_rhs_lift h a b c u v w).1
  have hstep_rhs2 := mp_step_fst h a BVr.1 u BVr.2
  have hstep_rhs2_1 : α U'1r BV1r.1 = Y := hstep_rhs2.1
  have hVr' : α ((β BVr.1).symm BVr.2) CWr.1 = ybeRight rS (α ((β b).symm v) c) b := by
    dsimp only [CWr, BVr, r]; rw [ybeRight_matchedProductSol, ybeLeft_matchedProductSol]
    exact (α _).apply_symm_apply _
  let V'1r := (β BV1r.1).symm BV1r.2
  let c₀ := α ((β B1r).symm u') (ybeRight rS (α ((β b).symm v) c) b)
  have hc₀_eq : α ((β Y).symm U'1r) (α V'1r CWr.1) = c₀ := by
    have happ := Equiv.Perm.ext_iff.mp hstep_rhs2.2.2.2 CWr.1
    simp only [Equiv.Perm.mul_apply, hVr'] at happ; exact happ
  have hc₀_bridge : c₀ = ybeRight rS b₀ b₁ := by
    have hb := mp_s3_bridge h b₁ (α ((β b).symm v) c) u'
    rw [← hB1r_eq, show (α u').symm b₁ = b from (α u').symm_apply_apply b] at hb; exact hb
  have hZ_eq : ybeRight rS b₀ X = ybeRight rS c₀ Y := by
    dsimp only [X, Y]; rw [hc₀_bridge, hB1r_eq]; exact ybe_braid_eq₃ hrS a b₁ b₀
  let V'2r := (β BV2r'.1).symm BV2r'.2; let t₂ := (β (α U'1r BV2r'.1)).symm U'1r
  have hαVr₂Cr₂ : α V'2r BV2r.1 = ybeRight rS (α V'1r CWr.1) BV1r.1 := by
    dsimp only [BV2r, V'2r, BV2r', V'1r, r]
    rw [ybeRight_matchedProductSol, ybeLeft_matchedProductSol]; exact (α _).apply_symm_apply _
  have hs3_rhs : ybeRight rS (α V'1r CWr.1) BV1r.1 = (α t₂).symm (ybeRight rS c₀ Y) := by
    have hs := mp_s3_step_inv h Y (α V'1r CWr.1) U'1r
    have hUY : (α U'1r).symm Y = BV1r.1 := by
      rw [← hstep_rhs2_1]; exact (α U'1r).symm_apply_apply _
    rw [hUY, ← mp_ybeLeft_fst h BV1r.1 CWr.1 BV1r.2 CWr.2, hc₀_eq] at hs; exact hs
  have hstep3 := mp_step_fst h AU.1 B₁V₁.1 AU.2 B₁V₁.2
  have hstep3_1 : α ((β A₂U₂.1).symm A₂U₂.2) B₂V₂.1 = ybeRight rS (α U' B₁V₁.1) AU.1 :=
    hstep3.1
  have hstep3_4 :
      α ((β (ybeRight rS (α U' B₁V₁.1) AU.1)).symm ((β A₂U₂.1).symm A₂U₂.2)) *
        α ((β B₂V₂.1).symm B₂V₂.2) = α t₁ * α V'₁ := hstep3.2.2.2
  have hαt : α t₂ * α V'2r = α t₁ * α V'₁ := by
    have ht₂ : (β (ybeRight rS (α U' B₁V₁.1) AU.1)).symm ((β A₂U₂.1).symm A₂U₂.2) = t₂ := by
      have hB₂_eq : ybeRight rS (α U' B₁V₁.1) AU.1 = α U'1r BV2r'.1 := by
        rw [← hstep3_1, h1, h2]
      rw [hB₂_eq, h1]
    have hVr₂ : (β B₂V₂.1).symm B₂V₂.2 = V'2r := by rw [h2]
    rw [← ht₂, ← hVr₂]; exact hstep3_4
  have hC_eq : (α t₁ * α V'₁) C₁W₁.1 = (α t₂ * α V'2r) BV2r.1 := by
    simp only [Equiv.Perm.mul_apply]
    rw [hαV₁C₁, hs3_lhs, (α t₁).apply_symm_apply, hαVr₂Cr₂, hs3_rhs, (α t₂).apply_symm_apply,
      hZ_eq]
  rw [← hαt] at hC_eq; exact (α t₂ * α V'2r).injective hC_eq

private lemma matched_braid_eq₃ (hrS : IsYBESolution rS) (hrT : IsYBESolution rT)
    (h : MatchedProductSolSystem rS rT α β) (x y z : S × T) :
    let r := matchedProductSol rS rT α β
    ybeRight r z (ybeRight r y x) =
      ybeRight r (ybeRight r z y) (ybeRight r (ybeLeft r y z) x) :=
  Prod.ext (matched_braid_eq₃_fst hrS hrT h x y z)
    (matched_braid_eq₃_fst hrT hrS h.symm x.swap y.swap z.swap)

end MatchedProductProof

/-- The matched product of two set-theoretic Yang--Baxter solutions $(S, r_S)$ and $(T, r_T)$
equipped with a `YangBaxter.MatchedProductSolSystem` is a set-theoretic Yang--Baxter solution
on $S \times T$. -/
theorem isYBESolution_matchedProductSol {S T : Type*}
    {rS : S × S → S × S} {rT : T × T → T × T}
    {α : T → Equiv.Perm S} {β : S → Equiv.Perm T}
    (hrS : IsYBESolution rS) (hrT : IsYBESolution rT)
    (hsys : MatchedProductSolSystem rS rT α β) :
    IsYBESolution (matchedProductSol rS rT α β) :=
  isYBESolution_of_ybe_braid (matched_braid_eq₁ hrS hrT hsys)
    (matched_braid_eq₂ hrS hrT hsys) (matched_braid_eq₃ hrS hrT hsys)

/-- Nontrivial witness of a `YangBaxter.MatchedProductSolSystem` with nontrivial actions
$\alpha \neq 1$ and $\beta \neq 1$ on non-swap base solutions, yielding a twisted matched
product Yang--Baxter solution distinct from the direct product. -/
theorem exists_nontrivial_matchedProductSolSystem :
    ∃ (S T : Type) (rS : S × S → S × S) (rT : T × T → T × T)
      (α : T → Equiv.Perm S) (β : S → Equiv.Perm T),
      Nontrivial S ∧ Nontrivial T ∧ IsYBESolution rS ∧ IsYBESolution rT ∧
      MatchedProductSolSystem rS rT α β ∧ (∃ u, α u ≠ 1) ∧ (∃ a, β a ≠ 1) ∧
      IsYBESolution (matchedProductSol rS rT α β) ∧
      matchedProductSol rS rT α β ≠ prodSol rS rT := by
  let rB : Bool × Bool → Bool × Bool := fun p ↦ (!p.2, !p.1)
  have hrB : IsYBESolution rB := (isYBESolution_iff_forall rB).mpr (by decide)
  let σ : Equiv.Perm Bool := Equiv.swap false true
  let α : Bool → Equiv.Perm Bool := fun _ ↦ σ; let β : Bool → Equiv.Perm Bool := fun _ ↦ σ
  have hsys : MatchedProductSolSystem rB rB α β :=
    ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl,
      fun a b u ↦ by cases a <;> cases b <;> cases u <;> rfl,
      fun a u v ↦ by cases a <;> cases u <;> cases v <;> rfl,
      fun a u ↦ funext fun b ↦ by cases a <;> cases u <;> cases b <;> rfl,
      fun a u ↦ funext fun v ↦ by cases a <;> cases u <;> cases v <;> rfl⟩
  refine ⟨Bool, Bool, rB, rB, α, β, inferInstance, inferInstance, hrB, hrB, hsys,
    ⟨false, by intro h; exact Bool.noConfusion (Equiv.Perm.ext_iff.mp h false)⟩,
    ⟨false, by intro h; exact Bool.noConfusion (Equiv.Perm.ext_iff.mp h false)⟩,
    isYBESolution_matchedProductSol hrB hrB hsys, ?_⟩
  intro heq
  have h := congr_arg Prod.fst (congr_fun heq ((false, false), (false, false)))
  simp only [matchedProductSol_apply, prodSol_apply] at h; revert h; decide

end MatchedProduct

/-! ### Section 4: Strong Semilattice of Set-Theoretic Solutions -/

section StrongSemilattice

/-- Inverse-system bundle over a meet-semilattice $Y$ of set-theoretic maps $r_\alpha$ on fibers
$X_\alpha$, with compatible solution homomorphisms $\phi_{\alpha,\beta} : X_\alpha \to
X_\beta$ for $\beta \le \alpha$. -/
@[ext] structure SolStrongSemilatticeBundle (Y : Type*) [SemilatticeInf Y] (X : Y → Type*)
    (r : ∀ α, X α × X α → X α × X α) where
  /-- Transition map $\phi_{\alpha,\beta} : X_\alpha \to X_\beta$ for $\beta \le \alpha$. -/
  map : ∀ ⦃α β : Y⦄, β ≤ α → X α → X β
  /-- Identity law $\phi_{\alpha,\alpha} = \mathrm{id}_{X_\alpha}$. -/
  map_refl : ∀ (α : Y) (x : X α), map le_rfl x = x
  /-- Functoriality $\phi_{\beta,\gamma}(\phi_{\alpha,\beta}(x)) = \phi_{\alpha,\gamma}(x)$. -/
  map_comp : ∀ ⦃α β γ : Y⦄ (h₁ : β ≤ α) (h₂ : γ ≤ β) (x : X α),
    map h₂ (map h₁ x) = map (h₂.trans h₁) x
  /-- Compatibility of transition maps with the fiber maps $r_\alpha$. -/
  map_sol : ∀ ⦃α β : Y⦄ (h : β ≤ α), IsSolHom (r α) (r β) (map h)

attribute [simp, grind =] SolStrongSemilatticeBundle.map_refl SolStrongSemilatticeBundle.map_comp

section StrongSemilatticeAPI
variable {Y : Type*} [SemilatticeInf Y] {X : Y → Type*} {r : ∀ α, X α × X α → X α × X α}
  (B : SolStrongSemilatticeBundle Y X r)

/-- Strong semilattice sum map on $\Sigma_{\alpha \in Y} X_\alpha$ determined by a
`YangBaxter.SolStrongSemilatticeBundle`. -/
def strongSemilatticeSol : (Σ α : Y, X α) × (Σ α : Y, X α) → (Σ α : Y, X α) × (Σ α : Y, X α) :=
  fun p ↦
    (⟨p.1.1 ⊓ p.2.1, (r (p.1.1 ⊓ p.2.1)
      (B.map inf_le_left p.1.2, B.map inf_le_right p.2.2)).1⟩,
     ⟨p.1.1 ⊓ p.2.1, (r (p.1.1 ⊓ p.2.1)
      (B.map inf_le_left p.1.2, B.map inf_le_right p.2.2)).2⟩)

lemma strongSemilatticeSol_def (p q : Σ α : Y, X α) :
    strongSemilatticeSol B (p, q) =
      (⟨p.1 ⊓ q.1, (r (p.1 ⊓ q.1) (B.map inf_le_left p.2, B.map inf_le_right q.2)).1⟩,
       ⟨p.1 ⊓ q.1, (r (p.1 ⊓ q.1) (B.map inf_le_left p.2, B.map inf_le_right q.2)).2⟩) := (rfl)

/-- Evaluation of `YangBaxter.strongSemilatticeSol` on general sigma elements. -/
lemma strongSemilatticeSol_apply (p q : Σ α : Y, X α) :
    strongSemilatticeSol B (p, q) =
      (⟨p.1 ⊓ q.1, (r (p.1 ⊓ q.1) (B.map inf_le_left p.2, B.map inf_le_right q.2)).1⟩,
       ⟨p.1 ⊓ q.1, (r (p.1 ⊓ q.1) (B.map inf_le_left p.2, B.map inf_le_right q.2)).2⟩) := (rfl)

@[simp, grind =] lemma strongSemilatticeSol_mk_mk (α β : Y) (a : X α) (b : X β) :
    strongSemilatticeSol B (⟨α, a⟩, ⟨β, b⟩) =
      (⟨α ⊓ β, (r (α ⊓ β) (B.map inf_le_left a, B.map inf_le_right b)).1⟩,
       ⟨α ⊓ β, (r (α ⊓ β) (B.map inf_le_left a, B.map inf_le_right b)).2⟩) := (rfl)

private lemma strongSemilatticeSol_pair_eq {α β γ : Y} (hγ : α ⊓ β = γ)
    (h₁ : γ ≤ α) (h₂ : γ ≤ β) (a : X α) (b : X β) :
    strongSemilatticeSol B (⟨α, a⟩, ⟨β, b⟩) =
      (⟨γ, (r γ (B.map h₁ a, B.map h₂ b)).1⟩, ⟨γ, (r γ (B.map h₁ a, B.map h₂ b)).2⟩) := by
  rw [strongSemilatticeSol_mk_mk]
  have hgen : ∀ (δ : Y) (ha : δ ≤ α) (hb : δ ≤ β), δ = γ →
      ((⟨δ, (r δ (B.map ha a, B.map hb b)).1⟩,
        ⟨δ, (r δ (B.map ha a, B.map hb b)).2⟩) : (Σ η, X η) × (Σ η, X η)) =
      (⟨γ, (r γ (B.map h₁ a, B.map h₂ b)).1⟩, ⟨γ, (r γ (B.map h₁ a, B.map h₂ b)).2⟩) := by
    intro _ _ _ he; subst he; rfl
  exact hgen (α ⊓ β) inf_le_left inf_le_right hγ

/-- Evaluation of `YangBaxter.strongSemilatticeSol` when $\alpha \le \beta$. -/
theorem strongSemilatticeSol_of_le {α β : Y} (h : α ≤ β) (a : X α) (b : X β) :
    strongSemilatticeSol B (⟨α, a⟩, ⟨β, b⟩) =
      (⟨α, (r α (a, B.map h b)).1⟩, ⟨α, (r α (a, B.map h b)).2⟩) := by
  rw [strongSemilatticeSol_pair_eq B (inf_eq_left.mpr h) le_rfl h a b, B.map_refl]

/-- Evaluation of `YangBaxter.strongSemilatticeSol` when $\beta \le \alpha$. -/
theorem strongSemilatticeSol_of_le_right {α β : Y} (h : β ≤ α) (a : X α) (b : X β) :
    strongSemilatticeSol B (⟨α, a⟩, ⟨β, b⟩) =
      (⟨β, (r β (B.map h a, b)).1⟩, ⟨β, (r β (B.map h a, b)).2⟩) := by
  rw [strongSemilatticeSol_pair_eq B (inf_eq_right.mpr h) h le_rfl a b, B.map_refl]

/-- Evaluation of `YangBaxter.strongSemilatticeSol` on two elements in the same fiber
$X_\alpha$. -/
theorem strongSemilatticeSol_mk_same {α : Y} (a b : X α) :
    strongSemilatticeSol B (⟨α, a⟩, ⟨α, b⟩) =
      (⟨α, (r α (a, b)).1⟩, ⟨α, (r α (a, b)).2⟩) := by
  rw [strongSemilatticeSol_of_le B le_rfl a b, B.map_refl]

/-- Each fiber inclusion $X_\alpha \hookrightarrow \Sigma_{\gamma \in Y} X_\gamma$ is a
solution homomorphism into `YangBaxter.strongSemilatticeSol B`. -/
theorem isSolHom_sigmaMk (α : Y) : IsSolHom (r α) (strongSemilatticeSol B) (Sigma.mk α) :=
  fun a b ↦ strongSemilatticeSol_mk_same B a b

private lemma map_heq_of_eq {α δ δ' : Y} (hδ : δ = δ') (h₁ : δ ≤ α) (h₂ : δ' ≤ α) (a : X α) :
    HEq (B.map h₁ a) (B.map h₂ a) := by
  subst hδ; rfl

private lemma strongSemilattice_lhs {α β γ : Y} (a : X α) (b : X β) (c : X γ) :
    let δ := (α ⊓ β) ⊓ γ
    let t := map12 (r δ) (map23 (r δ) (map12 (r δ)
      (B.map (inf_le_left.trans inf_le_left) a,
       B.map (inf_le_left.trans inf_le_right) b, B.map inf_le_right c)))
    map12 (strongSemilatticeSol B) (map23 (strongSemilatticeSol B)
        (map12 (strongSemilatticeSol B) (⟨α, a⟩, ⟨β, b⟩, ⟨γ, c⟩))) =
      (⟨δ, t.1⟩, ⟨δ, t.2.1⟩, ⟨δ, t.2.2⟩) := by
  intro δ _
  have h12 : map12 (strongSemilatticeSol B) (⟨α, a⟩, ⟨β, b⟩, ⟨γ, c⟩) =
      (⟨α ⊓ β, (r (α ⊓ β) (B.map inf_le_left a, B.map inf_le_right b)).1⟩,
       ⟨α ⊓ β, (r (α ⊓ β) (B.map inf_le_left a, B.map inf_le_right b)).2⟩, ⟨γ, c⟩) := by
    simp only [map12_apply, strongSemilatticeSol_mk_mk]
  have hhom := B.map_sol (inf_le_left : δ ≤ α ⊓ β) (B.map inf_le_left a) (B.map inf_le_right b)
  have ha₁ : B.map (inf_le_left : δ ≤ α ⊓ β)
      (r (α ⊓ β) (B.map inf_le_left a, B.map inf_le_right b)).1 =
      (r δ (B.map (inf_le_left.trans inf_le_left) a,
        B.map (inf_le_left.trans inf_le_right) b)).1 := by
    simpa only [B.map_comp] using (congr_arg Prod.fst hhom).symm
  have hb₁ : B.map (inf_le_left : δ ≤ α ⊓ β)
      (r (α ⊓ β) (B.map inf_le_left a, B.map inf_le_right b)).2 =
      (r δ (B.map (inf_le_left.trans inf_le_left) a,
        B.map (inf_le_left.trans inf_le_right) b)).2 := by
    simpa only [B.map_comp] using (congr_arg Prod.snd hhom).symm
  rw [h12, map23_apply, strongSemilatticeSol_mk_mk, hb₁,
    map12_apply, strongSemilatticeSol_of_le_right B (inf_le_left : δ ≤ α ⊓ β), ha₁]; rfl

private lemma strongSemilattice_rhs {α β γ : Y} (a : X α) (b : X β) (c : X γ) :
    let δ' := α ⊓ (β ⊓ γ)
    let t' := map23 (r δ') (map12 (r δ') (map23 (r δ')
      (B.map inf_le_left a, B.map (inf_le_right.trans inf_le_left) b,
       B.map (inf_le_right.trans inf_le_right) c)))
    map23 (strongSemilatticeSol B) (map12 (strongSemilatticeSol B)
        (map23 (strongSemilatticeSol B) (⟨α, a⟩, ⟨β, b⟩, ⟨γ, c⟩))) =
      (⟨δ', t'.1⟩, ⟨δ', t'.2.1⟩, ⟨δ', t'.2.2⟩) := by
  intro δ' _
  have h23 : map23 (strongSemilatticeSol B) (⟨α, a⟩, ⟨β, b⟩, ⟨γ, c⟩) =
      (⟨α, a⟩, ⟨β ⊓ γ, (r (β ⊓ γ) (B.map inf_le_left b, B.map inf_le_right c)).1⟩,
       ⟨β ⊓ γ, (r (β ⊓ γ) (B.map inf_le_left b, B.map inf_le_right c)).2⟩) := by
    simp only [map23_apply, strongSemilatticeSol_mk_mk]
  have hhom := B.map_sol (inf_le_right : δ' ≤ β ⊓ γ) (B.map inf_le_left b) (B.map inf_le_right c)
  have hb₁ : B.map (inf_le_right : δ' ≤ β ⊓ γ)
      (r (β ⊓ γ) (B.map inf_le_left b, B.map inf_le_right c)).1 =
      (r δ' (B.map (inf_le_right.trans inf_le_left) b,
        B.map (inf_le_right.trans inf_le_right) c)).1 := by
    simpa only [B.map_comp] using (congr_arg Prod.fst hhom).symm
  have hc₁ : B.map (inf_le_right : δ' ≤ β ⊓ γ)
      (r (β ⊓ γ) (B.map inf_le_left b, B.map inf_le_right c)).2 =
      (r δ' (B.map (inf_le_right.trans inf_le_left) b,
        B.map (inf_le_right.trans inf_le_right) c)).2 := by
    simpa only [B.map_comp] using (congr_arg Prod.snd hhom).symm
  rw [h23, map12_apply, strongSemilatticeSol_mk_mk, hb₁,
    map23_apply, strongSemilatticeSol_of_le B (inf_le_right : δ' ≤ β ⊓ γ), hc₁]; rfl

omit [SemilatticeInf Y] in
private lemma strongSemilattice_assoc_eq {δ δ' : Y} (hδ : δ = δ')
    (x₁ : X δ) (y₁ : X δ') (x₂ : X δ) (y₂ : X δ') (x₃ : X δ) (y₃ : X δ')
    (e₁ : HEq x₁ y₁) (e₂ : HEq x₂ y₂) (e₃ : HEq x₃ y₃) (hsol : IsYBESolution (r δ)) :
    let t := map12 (r δ) (map23 (r δ) (map12 (r δ) (x₁, x₂, x₃)))
    let t' := map23 (r δ') (map12 (r δ') (map23 (r δ') (y₁, y₂, y₃)))
    ((⟨δ, t.1⟩, ⟨δ, t.2.1⟩, ⟨δ, t.2.2⟩) : (Σ η, X η) × (Σ η, X η) × (Σ η, X η)) =
      (⟨δ', t'.1⟩, ⟨δ', t'.2.1⟩, ⟨δ', t'.2.2⟩) := by
  subst hδ; rw [eq_of_heq e₁, eq_of_heq e₂, eq_of_heq e₃]
  exact congrArg
    (fun u : X δ × X δ × X δ ↦
      ((⟨δ, u.1⟩, ⟨δ, u.2.1⟩, ⟨δ, u.2.2⟩) : (Σ η, X η) × (Σ η, X η) × (Σ η, X η)))
    ((isYBESolution_iff_forall (r δ)).mp hsol y₁ y₂ y₃)

/-- The strong semilattice sum of a family of set-theoretic Yang--Baxter solutions $(X_\alpha,
r_\alpha)$ over a meet-semilattice $Y$ is a set-theoretic Yang--Baxter solution on
$\Sigma_{\alpha \in Y} X_\alpha$. -/
theorem isYBESolution_strongSemilatticeSol (hr : ∀ α : Y, IsYBESolution (r α)) :
    IsYBESolution (strongSemilatticeSol B) := by
  refine (isYBESolution_iff_forall _).mpr fun ⟨α, a⟩ ⟨β, b⟩ ⟨γ, c⟩ ↦ ?_
  rw [strongSemilattice_lhs B a b c, strongSemilattice_rhs B a b c]
  have hδ : (α ⊓ β) ⊓ γ = α ⊓ (β ⊓ γ) := inf_assoc α β γ
  exact strongSemilattice_assoc_eq hδ _ _ _ _ _ _
    (map_heq_of_eq B hδ _ _ a) (map_heq_of_eq B hδ _ _ b) (map_heq_of_eq B hδ _ _ c) (hr _)

end StrongSemilatticeAPI

/-- Nontrivial varying-fiber witness of `YangBaxter.SolStrongSemilatticeBundle` over `Bool`,
combining `Fin 2` and `Fin 4` with a non-swap fiber solution and yielding a non-bijective
strong semilattice Yang--Baxter solution. -/
theorem exists_nontrivial_strongSemilatticeSol :
    ∃ (Y : Type) (_ : SemilatticeInf Y) (X : Y → Type) (r : ∀ α, X α × X α → X α × X α)
      (B : SolStrongSemilatticeBundle Y X r),
      Nontrivial Y ∧ (∀ α, IsYBESolution (r α)) ∧ IsYBESolution (strongSemilatticeSol B) ∧
      ¬ Function.Bijective (strongSemilatticeSol B) ∧
      ∃ α : Y, r α ≠ Prod.swap := by
  let X : Bool → Type
    | false => Fin 2
    | true => Fin 4
  let r : ∀ α : Bool, X α × X α → X α × X α
    | false => Prod.swap
    | true => fun p ↦ (⟨p.2.1 % 2, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩,
        ⟨p.1.1 % 2, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩)
  let B : SolStrongSemilatticeBundle Bool X r :=
    { map := fun {α β} h x ↦ match α, β, x with
        | false, false, x => x
        | true, true, x => x
        | true, false, x => ⟨x.1 % 2, Nat.mod_lt _ (by decide)⟩
        | false, true, _ => False.elim (absurd h (by decide))
      map_refl := fun α x ↦ by cases α <;> rfl
      map_comp := fun {α β γ} h₁ h₂ x ↦ by
        cases α <;> cases β <;> cases γ <;>
          first | rfl | exact False.elim (absurd h₁ (by decide)) |
            exact False.elim (absurd h₂ (by decide))
      map_sol := fun {α β} h x y ↦ by
        cases α <;> cases β <;>
          first | rfl | exact False.elim (absurd h (by decide)) | (ext <;> simp [r]) }
  have hr : ∀ α : Bool, IsYBESolution (r α) := fun α ↦ by
    cases α
    · exact isYBESolution_swap
    · exact (isYBESolution_iff_forall _).mpr (by decide)
  refine ⟨Bool, inferInstance, X, r, B, inferInstance, hr,
    isYBESolution_strongSemilatticeSol B hr, ?_, ⟨true, ?_⟩⟩
  · intro hbij
    have heq : ((⟨true, (0 : Fin 4)⟩, ⟨true, (0 : Fin 4)⟩) :
        (Σ α : Bool, X α) × Σ α : Bool, X α) =
        (⟨true, (2 : Fin 4)⟩, ⟨true, (0 : Fin 4)⟩) :=
      hbij.1 (by
        rw [strongSemilatticeSol_mk_same B, strongSemilatticeSol_mk_same B]
        refine Prod.ext ?_ ?_ <;> refine Sigma.ext rfl (heq_of_eq ?_) <;>
          exact Fin.ext (by simp [r]))
    have hval := congr_arg Prod.fst heq
    have hfin : (0 : Fin 4) = 2 := by injection hval with _ h'
    exact absurd hfin (by decide)
  · intro h; exact absurd (congr_fun h ((2 : Fin 4), (0 : Fin 4))) (by decide)

end StrongSemilattice

end YangBaxter
