module

public import PaperLib.GroupTheory.Geometric.MixedIdentity.Defs
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.GroupAction.Basic

import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import TauCeti.GroupTheory.FreeGroup.Syllables

/-!
# Multi-Variable Mixed Identities, Singular Words, and Oligomorphic Actions

This module extends the single-variable mixed-identity theory from
`PaperLib.GroupTheory.Geometric.MixedIdentity.Defs` to arbitrary variable index types $\iota$ via
the free product $G ∗ F(\iota)$ (`G ∗ FreeGroup ι`), proved under standard Lean axioms:

- **Evaluation, augmentation, and singularity**: `PaperLib.Group.mixedWordEvalHom` and
  `PaperLib.Group.mixedWordEval` evaluate words $w \in G ∗ F(\iota)$ under variable assignments
  `f : ι → G`. A word $w$ is *singular* (`PaperLib.Group.IsSingularWord`) if it lies in the kernel
  of the natural augmentation `Monoid.Coprod.snd : G ∗ FreeGroup ι →* FreeGroup ι`, and *regular*
  otherwise. A nontrivial word vanishing identically on $G^\iota$ is a multi-variable mixed
  identity (`PaperLib.Group.IsMultiMixedIdentity`); `PaperLib.Group.IsMultiMixedIdentityFree G ι`
  asserts that no such identity exists, and `PaperLib.Group.AllMixedIdentitiesSingular G` asserts
  that every finite-variable mixed identity of $G$ is singular.
- **Equivalence of single- and multi-variable MIF**: for every group $G$ and every nonempty index
  type $\iota$, `PaperLib.Group.isMixedIdentityFree_iff_isMultiMixedIdentityFree` proves that
  `PaperLib.Group.IsMixedIdentityFree G ↔ PaperLib.Group.IsMultiMixedIdentityFree G ι`, by
  embedding finitely supported multi-variable words into $G ∗ \mathbb{Z}$ via alternating
  conjugate powers of a nontrivial constant.
- **Oligomorphic permutation groups and the Bodirsky–Schneider–Thom conjecture**:
  `PaperLib.MulAction.IsOligomorphic G Ω` records that `G` has finitely many orbits on `Fin n → Ω`
  for every `n : ℕ` (instantiated on `Equiv.Perm α` via `PaperLib.Equiv.Perm.instIsOligomorphic`
  and refuted for integer translation on `ℤ`), and
  `PaperLib.Group.OligomorphicMixedIdentityConjecture` states the open conjecture of Bodirsky,
  Schneider, and Thom that every oligomorphic permutation group on a countably infinite set has
  only singular mixed identities.

## Main definitions

- `PaperLib.Group.mixedWordEvalHom`, `PaperLib.Group.mixedWordEval`,
  `PaperLib.Group.IsSingularWord`, `PaperLib.Group.IsMultiMixedIdentity`,
  `PaperLib.Group.IsMultiMixedIdentityFree`, `PaperLib.Group.AllMixedIdentitiesSingular`.
- `PaperLib.MulAction.IsOligomorphic`, `PaperLib.Group.OligomorphicMixedIdentityConjecture`.

## Main results

- `PaperLib.Group.isMixedIdentityFree_iff_isMultiMixedIdentityFree`,
  `PaperLib.Group.IsMixedIdentityFree.exists_multiEval_ne_one`,
  `PaperLib.Group.allMixedIdentitiesSingular_iff_forall_type`,
  `PaperLib.Group.IsMixedIdentityFree.allMixedIdentitiesSingular`,
  `PaperLib.MulEquiv.isMultiMixedIdentityFree_iff`,
  `PaperLib.MulEquiv.allMixedIdentitiesSingular_iff`.
- `PaperLib.MulAction.isOligomorphic_congr`, `PaperLib.Equiv.Perm.instIsOligomorphic`.
- Witnesses and separations: `PaperLib.Group.isMultiMixedIdentityFree_freeGroup`,
  `PaperLib.Group.not_isMultiMixedIdentityFree_of_abelian`,
  `PaperLib.Group.not_allMixedIdentitiesSingular_of_abelian`,
  `PaperLib.Int.not_isOligomorphic_vadd`.

## References

* M. Bodirsky, J. Schneider, and A. Thom, *Mixed identities for oligomorphic automorphism groups*,
  J. Symbolic Logic (2025), doi:10.1017/jsl.2025.10123.
* P. J. Cameron, *Oligomorphic Permutation Groups*, London Mathematical Society Lecture Note
  Series 152, Cambridge University Press, Cambridge, 1990, doi:10.1017/cbo9780511549809.
* M. Hull and D. Osin, *Transitivity degrees of countable groups and acylindrical hyperbolicity*,
  Israel J. Math. 216 (2016), 307–353, doi:10.1007/s11856-016-1411-9.
* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory* (2001, reprint of 1977 ed.),
  Classics in Mathematics, Springer-Verlag, Berlin, doi:10.1007/978-3-642-61896-3.
-/

public section

open scoped commutatorElement Monoid.Coprod

namespace PaperLib

namespace Group

open _root_.Group

section MultiVarDefs

variable {G ι : Type*} [_root_.Group G]

/-- The evaluation homomorphism $G ∗ F(\iota) \to G$ fixing $G$ pointwise and mapping each
free generator `FreeGroup.of i` to `f i`. -/
@[expose] def mixedWordEvalHom (f : ι → G) : G ∗ FreeGroup ι →* G :=
  Monoid.Coprod.lift (MonoidHom.id G) (FreeGroup.lift f)

/-- Definitional unfolding of `PaperLib.Group.mixedWordEvalHom`. -/
theorem mixedWordEvalHom_def (f : ι → G) :
    mixedWordEvalHom f = Monoid.Coprod.lift (MonoidHom.id G) (FreeGroup.lift f) := rfl

/-- Evaluating `PaperLib.Group.mixedWordEvalHom f` on a constant `Monoid.Coprod.inl a` returns
`a`. -/
@[simp, grind =]
theorem mixedWordEvalHom_inl (f : ι → G) (a : G) :
    mixedWordEvalHom f (Monoid.Coprod.inl a) = a := rfl

/-- Evaluating `PaperLib.Group.mixedWordEvalHom f` on `Monoid.Coprod.inr v` returns
`FreeGroup.lift f v`. -/
@[simp, grind =]
theorem mixedWordEvalHom_inr (f : ι → G) (v : FreeGroup ι) :
    mixedWordEvalHom f (Monoid.Coprod.inr v) = FreeGroup.lift f v := rfl

/-- Evaluating `PaperLib.Group.mixedWordEvalHom f` on variable `FreeGroup.of i` returns
`f i`. -/
theorem mixedWordEvalHom_inr_of (f : ι → G) (i : ι) :
    mixedWordEvalHom f (Monoid.Coprod.inr (FreeGroup.of i)) = f i := by
  simp [mixedWordEvalHom_def]

/-- Evaluation of a multi-variable mixed word $w \in G ∗ F(\iota)$ at `f : ι → G`. -/
@[expose] def mixedWordEval (w : G ∗ FreeGroup ι) (f : ι → G) : G :=
  mixedWordEvalHom f w

/-- Definitional unfolding of `PaperLib.Group.mixedWordEval`. -/
theorem mixedWordEval_def (w : G ∗ FreeGroup ι) (f : ι → G) :
    mixedWordEval w f = mixedWordEvalHom f w := rfl

/-- Evaluating a constant `Monoid.Coprod.inl a` at `f` returns `a`. -/
@[simp, grind =]
theorem mixedWordEval_inl (a : G) (f : ι → G) :
    mixedWordEval (Monoid.Coprod.inl a : G ∗ FreeGroup ι) f = a := rfl

/-- Evaluating `Monoid.Coprod.inr v` at `f` returns `FreeGroup.lift f v`. -/
@[simp, grind =]
theorem mixedWordEval_inr (v : FreeGroup ι) (f : ι → G) :
    mixedWordEval (Monoid.Coprod.inr v : G ∗ FreeGroup ι) f = FreeGroup.lift f v := rfl

/-- Evaluating variable `FreeGroup.of i` at `f` returns `f i`. -/
theorem mixedWordEval_inr_of (i : ι) (f : ι → G) :
    mixedWordEval (Monoid.Coprod.inr (FreeGroup.of i) : G ∗ FreeGroup ι) f = f i := by
  simp [mixedWordEval_def]

/-- Evaluation of multi-variable mixed words preserves multiplication. -/
@[simp, grind =]
theorem mixedWordEval_mul (u v : G ∗ FreeGroup ι) (f : ι → G) :
    mixedWordEval (u * v) f = mixedWordEval u f * mixedWordEval v f :=
  (mixedWordEvalHom f).map_mul u v

/-- Evaluation of multi-variable mixed words preserves inversion. -/
@[simp, grind =]
theorem mixedWordEval_inv (u : G ∗ FreeGroup ι) (f : ι → G) :
    mixedWordEval u⁻¹ f = (mixedWordEval u f)⁻¹ :=
  (mixedWordEvalHom f).map_inv u

/-- Evaluation of `1 : G ∗ FreeGroup ι` returns `1 : G`. -/
@[simp, grind =]
theorem mixedWordEval_one (f : ι → G) :
    mixedWordEval (1 : G ∗ FreeGroup ι) f = 1 :=
  (mixedWordEvalHom f).map_one

/-- Evaluation of multi-variable mixed words preserves natural powers. -/
@[simp, grind =]
theorem mixedWordEval_pow (u : G ∗ FreeGroup ι) (n : ℕ) (f : ι → G) :
    mixedWordEval (u ^ n) f = mixedWordEval u f ^ n :=
  (mixedWordEvalHom f).map_pow u n

/-- Evaluation of multi-variable mixed words preserves integer powers. -/
@[simp, grind =]
theorem mixedWordEval_zpow (u : G ∗ FreeGroup ι) (k : ℤ) (f : ι → G) :
    mixedWordEval (u ^ k) f = mixedWordEval u f ^ k :=
  (mixedWordEvalHom f).map_zpow u k

/-- Evaluation of multi-variable mixed words preserves commutators. -/
@[simp, grind =]
theorem mixedWordEval_commutator (u v : G ∗ FreeGroup ι) (f : ι → G) :
    mixedWordEval ⁅u, v⁆ f = ⁅mixedWordEval u f, mixedWordEval v f⁆ := by
  simp [commutatorElement_def]

/-- A word $w \in G ∗ F(\iota)$ is *singular* (`PaperLib.Group.IsSingularWord`) if it lies in the
kernel of the natural augmentation homomorphism `Monoid.Coprod.snd : G ∗ FreeGroup ι →* FreeGroup ι`
forgetting constants. -/
@[expose] def IsSingularWord (w : G ∗ FreeGroup ι) : Prop :=
  Monoid.Coprod.snd w = 1

/-- Definitional unfolding of `PaperLib.Group.IsSingularWord`. -/
theorem isSingularWord_def (w : G ∗ FreeGroup ι) :
    IsSingularWord w = (Monoid.Coprod.snd w = 1) := rfl

/-- Characterization of `PaperLib.Group.IsSingularWord`. -/
@[simp, grind =]
theorem isSingularWord_iff {w : G ∗ FreeGroup ι} :
    IsSingularWord w ↔ Monoid.Coprod.snd w = 1 := Iff.rfl

/-- The identity word is singular. -/
theorem isSingularWord_one : IsSingularWord (1 : G ∗ FreeGroup ι) :=
  map_one _

/-- Every constant word `Monoid.Coprod.inl a` is singular. -/
theorem isSingularWord_inl (a : G) :
    IsSingularWord (Monoid.Coprod.inl a : G ∗ FreeGroup ι) :=
  Monoid.Coprod.snd_apply_inl a

/-- No generator `Monoid.Coprod.inr (FreeGroup.of i)` is singular. -/
theorem not_isSingularWord_inr_of (i : ι) :
    ¬ IsSingularWord (Monoid.Coprod.inr (FreeGroup.of i) : G ∗ FreeGroup ι) := by
  simp [isSingularWord_iff, FreeGroup.of_ne_one]

/-- Inversion preserves `PaperLib.Group.IsSingularWord`. -/
theorem isSingularWord_inv_iff {w : G ∗ FreeGroup ι} :
    IsSingularWord w⁻¹ ↔ IsSingularWord w := by
  simp [isSingularWord_iff]

/-- Every conjugate commutator `⁅Monoid.Coprod.inl a, Monoid.Coprod.inr v⁆` is singular. -/
theorem isSingularWord_commutator_inl_inr (a : G) (v : FreeGroup ι) :
    IsSingularWord
      ⁅(Monoid.Coprod.inl a : G ∗ FreeGroup ι), (Monoid.Coprod.inr v : G ∗ FreeGroup ι)⁆ := by
  simp [isSingularWord_iff, commutatorElement_def]

/-- A word $w \in G ∗ F(\iota)$ is a *multi-variable mixed identity* for $G$ if $w \neq 1$ and
`PaperLib.Group.mixedWordEval w f = 1` for every variable assignment `f : ι → G`. -/
@[expose] def IsMultiMixedIdentity (w : G ∗ FreeGroup ι) : Prop :=
  w ≠ 1 ∧ ∀ f : ι → G, mixedWordEval w f = 1

/-- Definitional unfolding of `PaperLib.Group.IsMultiMixedIdentity`. -/
theorem isMultiMixedIdentity_def (w : G ∗ FreeGroup ι) :
    IsMultiMixedIdentity w = (w ≠ 1 ∧ ∀ f : ι → G, mixedWordEval w f = 1) := rfl

/-- Characterization of `PaperLib.Group.IsMultiMixedIdentity`. -/
@[grind =]
theorem isMultiMixedIdentity_iff {w : G ∗ FreeGroup ι} :
    IsMultiMixedIdentity w ↔ w ≠ 1 ∧ ∀ f : ι → G, mixedWordEval w f = 1 := Iff.rfl

end MultiVarDefs

section MultiVarProps

/-- A group $G$ is *$\iota$-variable mixed-identity-free* if no word $w \in G ∗ F(\iota)$ is a
mixed identity for $G$. -/
@[expose] def IsMultiMixedIdentityFree (G ι : Type*) [_root_.Group G] : Prop :=
  ∀ w : G ∗ FreeGroup ι, ¬ IsMultiMixedIdentity w

/-- Definitional unfolding of `PaperLib.Group.IsMultiMixedIdentityFree`. -/
theorem isMultiMixedIdentityFree_def (G ι : Type*) [_root_.Group G] :
    IsMultiMixedIdentityFree G ι = ∀ w : G ∗ FreeGroup ι, ¬ IsMultiMixedIdentity w := rfl

/-- Characterization of `PaperLib.Group.IsMultiMixedIdentityFree`. -/
@[grind =]
theorem isMultiMixedIdentityFree_iff (G ι : Type*) [_root_.Group G] :
    IsMultiMixedIdentityFree G ι ↔ ∀ w : G ∗ FreeGroup ι, ¬ IsMultiMixedIdentity w := Iff.rfl

/-- `IsMultiMixedIdentityFree G ι` holds iff every nontrivial word $w \in G ∗ F(\iota)$ admits a
nonvanishing evaluation `f : ι → G`. -/
theorem isMultiMixedIdentityFree_iff_forall_ne_one {G ι : Type*} [_root_.Group G] :
    IsMultiMixedIdentityFree G ι ↔
      ∀ w : G ∗ FreeGroup ι, w ≠ 1 → ∃ f : ι → G, mixedWordEval w f ≠ 1 := by
  simp only [isMultiMixedIdentityFree_iff, isMultiMixedIdentity_iff, not_and, not_forall]

/-- A group $G$ satisfies `AllMixedIdentitiesSingular G` if for every finite arity `r : ℕ`, every
mixed identity $w \in G ∗ F_r$ is singular (`PaperLib.Group.IsSingularWord w`). -/
@[expose] def AllMixedIdentitiesSingular (G : Type*) [_root_.Group G] : Prop :=
  ∀ (r : ℕ) (w : G ∗ FreeGroup (Fin r)), IsMultiMixedIdentity w → IsSingularWord w

/-- Definitional unfolding of `PaperLib.Group.AllMixedIdentitiesSingular`. -/
theorem allMixedIdentitiesSingular_def (G : Type*) [_root_.Group G] :
    AllMixedIdentitiesSingular G =
      ∀ (r : ℕ) (w : G ∗ FreeGroup (Fin r)), IsMultiMixedIdentity w → IsSingularWord w := rfl

/-- Characterization of `PaperLib.Group.AllMixedIdentitiesSingular`. -/
@[grind =]
theorem allMixedIdentitiesSingular_iff {G : Type*} [_root_.Group G] :
    AllMixedIdentitiesSingular G ↔
      ∀ (r : ℕ) (w : G ∗ FreeGroup (Fin r)), IsMultiMixedIdentity w → IsSingularWord w := Iff.rfl

end MultiVarProps

section MultiVarEquiv

private lemma exists_fin_embedding_map_eq {G : Type*} {ι : Type*} [_root_.Group G]
    (w : G ∗ FreeGroup ι) :
    ∃ (r : ℕ) (f : Fin r ↪ ι) (w₀ : G ∗ FreeGroup (Fin r)),
      Monoid.Coprod.map (MonoidHom.id G) (FreeGroup.map f) w₀ = w := by
  classical
  induction w using Monoid.Coprod.induction_on with
  | inl g =>
    exact ⟨0, ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩, Monoid.Coprod.inl g, by simp⟩
  | inr v =>
    let xs : List ι := (v.toWord.map Prod.fst).dedup
    have hnodup : xs.Nodup := List.nodup_dedup _
    let f : Fin xs.length ↪ ι :=
      ⟨fun i ↦ xs[i], fun i j hij ↦ Fin.ext (hnodup.getElem_inj_iff.mp hij)⟩
    let L₀ : List (Fin xs.length × Bool) :=
      (v.toWord : List (ι × Bool)).pmap (fun (p : ι × Bool) (hp : p.1 ∈ xs) ↦
        (⟨xs.idxOf p.1, List.idxOf_lt_length_of_mem hp⟩, p.2))
        (fun p hp ↦ List.mem_dedup.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
    refine ⟨xs.length, f, Monoid.Coprod.inr (FreeGroup.mk L₀), ?_⟩
    rw [Monoid.Coprod.map_apply_inr]
    congr 1
    have hpmap : ∀ (l : List (ι × Bool)) (hl : ∀ p ∈ l, p.1 ∈ xs),
        (l.pmap (fun (p : ι × Bool) (hp : p.1 ∈ xs) ↦
          (⟨xs.idxOf p.1, List.idxOf_lt_length_of_mem hp⟩, p.2)) hl).map
            (fun p ↦ (f p.1, p.2)) = l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons p l ih =>
        simp only [List.pmap_cons, List.map_cons]
        have hp : p.1 ∈ xs := hl p List.mem_cons_self
        have heq : f ⟨xs.idxOf p.1, List.idxOf_lt_length_of_mem hp⟩ = p.1 :=
          List.getElem_idxOf (List.idxOf_lt_length_of_mem hp)
        congr 1
        · exact Prod.ext heq rfl
        · exact ih (fun q hq ↦ hl q (.tail _ hq))
    have hmap : (L₀.map fun p ↦ (f p.1, p.2)) = v.toWord :=
      hpmap v.toWord (fun p hp ↦ List.mem_dedup.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
    change FreeGroup.mk (L₀.map fun p ↦ (f p.1, p.2)) = v
    rw [hmap, FreeGroup.mk_toWord]
  | mul x y ihx ihy =>
    obtain ⟨r₁, f₁, w₁, hw₁⟩ := ihx
    obtain ⟨r₂, f₂, w₂, hw₂⟩ := ihy
    let L₁ : List ι := List.ofFn f₁
    let L₂ : List ι := List.ofFn f₂
    let xs : List ι := (L₁ ++ L₂).dedup
    have hnodup : xs.Nodup := List.nodup_dedup _
    let f : Fin xs.length ↪ ι :=
      ⟨fun i ↦ xs[i], fun i j hij ↦ Fin.ext (hnodup.getElem_inj_iff.mp hij)⟩
    have hf₁_mem (i : Fin r₁) : f₁ i ∈ xs :=
      List.mem_dedup.mpr (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
    have hf₂_mem (j : Fin r₂) : f₂ j ∈ xs :=
      List.mem_dedup.mpr (List.mem_append_right _ (List.mem_ofFn.mpr ⟨j, rfl⟩))
    let g₁ : Fin r₁ → Fin xs.length := fun i ↦
      ⟨xs.idxOf (f₁ i), List.idxOf_lt_length_of_mem (hf₁_mem i)⟩
    let g₂ : Fin r₂ → Fin xs.length := fun j ↦
      ⟨xs.idxOf (f₂ j), List.idxOf_lt_length_of_mem (hf₂_mem j)⟩
    have hg₁ : f ∘ g₁ = f₁ :=
      funext fun i ↦ List.getElem_idxOf (List.idxOf_lt_length_of_mem (hf₁_mem i))
    have hg₂ : f ∘ g₂ = f₂ :=
      funext fun j ↦ List.getElem_idxOf (List.idxOf_lt_length_of_mem (hf₂_mem j))
    let u₁ := Monoid.Coprod.map (MonoidHom.id G) (FreeGroup.map g₁) w₁
    let u₂ := Monoid.Coprod.map (MonoidHom.id G) (FreeGroup.map g₂) w₂
    refine ⟨xs.length, f, u₁ * u₂, ?_⟩
    rw [map_mul]
    have hcomp₁ : (Monoid.Coprod.map (MonoidHom.id G) (FreeGroup.map f)).comp
        (Monoid.Coprod.map (MonoidHom.id G) (FreeGroup.map g₁)) =
        Monoid.Coprod.map (MonoidHom.id G) (FreeGroup.map f₁) := by
      apply Monoid.Coprod.hom_ext
      · ext a; simp
      · apply FreeGroup.ext_hom; intro i
        simpa [Function.comp_apply] using
          congrArg (fun a ↦ (Monoid.Coprod.inr (FreeGroup.of a) : G ∗ FreeGroup ι)) (congrFun hg₁ i)
    have hcomp₂ : (Monoid.Coprod.map (MonoidHom.id G) (FreeGroup.map f)).comp
        (Monoid.Coprod.map (MonoidHom.id G) (FreeGroup.map g₂)) =
        Monoid.Coprod.map (MonoidHom.id G) (FreeGroup.map f₂) := by
      apply Monoid.Coprod.hom_ext
      · ext a; simp
      · apply FreeGroup.ext_hom; intro j
        simpa [Function.comp_apply] using
          congrArg (fun a ↦ (Monoid.Coprod.inr (FreeGroup.of a) : G ∗ FreeGroup ι)) (congrFun hg₂ j)
    change (Monoid.Coprod.map (MonoidHom.id G) (FreeGroup.map f)).comp
        (Monoid.Coprod.map (MonoidHom.id G) (FreeGroup.map g₁)) w₁ *
      (Monoid.Coprod.map (MonoidHom.id G) (FreeGroup.map f)).comp
        (Monoid.Coprod.map (MonoidHom.id G) (FreeGroup.map g₂)) w₂ = x * y
    rw [hcomp₁, hcomp₂, hw₁, hw₂]

private lemma mixedWordEval_map_freeGroup {G ι κ : Type*} [_root_.Group G] (f : ι → κ)
    (h : κ → G) (w : G ∗ FreeGroup ι) :
    mixedWordEval (Monoid.Coprod.map (MonoidHom.id G) (FreeGroup.map f) w) h =
      mixedWordEval w (h ∘ f) := by
  have hcomp : (mixedWordEvalHom h).comp (Monoid.Coprod.map (MonoidHom.id G) (FreeGroup.map f)) =
      mixedWordEvalHom (h ∘ f) := by
    apply Monoid.Coprod.hom_ext
    · ext a; simp
    · apply FreeGroup.ext_hom
      intro i
      simp [Function.comp_apply]
  exact DFunLike.congr_fun hcomp w

private lemma exists_comp_eq_of_injective {ι κ : Type*} {G : Type*} [One G] (f : ι ↪ κ)
    (h₀ : ι → G) : ∃ h : κ → G, h ∘ f = h₀ := by
  classical
  refine ⟨fun y ↦ if hy : ∃ x : ι, f x = y then h₀ hy.choose else 1, funext fun x ↦ ?_⟩
  simp only [Function.comp_apply]
  split_ifs with hy
  · exact congrArg h₀ (f.injective hy.choose_spec)
  · exact absurd ⟨x, rfl⟩ hy

section EmbeddingFromMulti

universe u

private abbrev SingleFactor (G : Type u) (b : Bool) : Type u :=
  bif b then G else ULift.{u} (Multiplicative ℤ)

private abbrev MultiFactor (G : Type u) (r : ℕ) (b : Bool) : Type u :=
  bif b then G else ULift.{u} (FreeGroup (Fin r))

private instance instGroupSingleFactor (G : Type u) [_root_.Group G] :
    ∀ b : Bool, _root_.Group (SingleFactor G b)
  | true => ‹_root_.Group G›
  | false => (inferInstance : _root_.Group (ULift.{u} (Multiplicative ℤ)))

private instance instGroupMultiFactor (G : Type u) [_root_.Group G] (r : ℕ) :
    ∀ b : Bool, _root_.Group (MultiFactor G r b)
  | true => ‹_root_.Group G›
  | false => (inferInstance : _root_.Group (ULift.{u} (FreeGroup (Fin r))))

private def uliftMulEquiv (M : Type*) [Monoid M] : ULift.{u} M ≃* M where
  toEquiv := Equiv.ulift
  map_mul' _ _ := rfl

private def coprodSingleEquiv (G : Type u) [_root_.Group G] :
    G ∗ Multiplicative ℤ ≃* Monoid.CoprodI (SingleFactor G) :=
  MonoidHom.toMulEquiv
    (Monoid.Coprod.lift
      (Monoid.CoprodI.of (M := SingleFactor G) (i := true))
      ((Monoid.CoprodI.of (M := SingleFactor G) (i := false)).comp
        (uliftMulEquiv (Multiplicative ℤ)).symm.toMonoidHom))
    (Monoid.CoprodI.lift fun b ↦ match b with
      | true => Monoid.Coprod.inl
      | false => Monoid.Coprod.inr.comp (uliftMulEquiv (Multiplicative ℤ)).toMonoidHom)
    (Monoid.Coprod.hom_ext
      (by ext a; simp)
      (by ext; simp [uliftMulEquiv]))
    (Monoid.CoprodI.ext_hom _ _ fun b ↦ by cases b <;> ext x <;> simp [uliftMulEquiv])

private def coprodMultiEquiv (G : Type u) [_root_.Group G] (r : ℕ) :
    G ∗ FreeGroup (Fin r) ≃* Monoid.CoprodI (MultiFactor G r) :=
  MonoidHom.toMulEquiv
    (Monoid.Coprod.lift
      (Monoid.CoprodI.of (M := MultiFactor G r) (i := true))
      ((Monoid.CoprodI.of (M := MultiFactor G r) (i := false)).comp
        (uliftMulEquiv (FreeGroup (Fin r))).symm.toMonoidHom))
    (Monoid.CoprodI.lift fun b ↦ match b with
      | true => Monoid.Coprod.inl
      | false => Monoid.Coprod.inr.comp (uliftMulEquiv (FreeGroup (Fin r))).toMonoidHom)
    (Monoid.Coprod.hom_ext
      (by ext a; simp)
      (by ext; simp [uliftMulEquiv]))
    (Monoid.CoprodI.ext_hom _ _ fun b ↦ by cases b <;> ext x <;> simp [uliftMulEquiv])

private def zgen (k : ℤ) : ULift.{u} (Multiplicative ℤ) :=
  ⟨Multiplicative.ofAdd k⟩

private lemma zgen_eq_one_iff {k : ℤ} : zgen.{u} k = 1 ↔ k = 0 := by
  constructor
  · intro h
    simpa [zgen, toAdd_one] using congrArg (fun z : ULift.{u} (Multiplicative ℤ) ↦ z.down.toAdd) h
  · rintro rfl; ext; simp [zgen]

private lemma zgen_ne_one {k : ℤ} (hk : k ≠ 0) : zgen.{u} k ≠ 1 :=
  mt zgen_eq_one_iff.mp hk

private lemma zgen_mul (k₁ k₂ : ℤ) : zgen.{u} k₁ * zgen.{u} k₂ = zgen.{u} (k₁ + k₂) := by
  ext
  change Multiplicative.ofAdd k₁ * Multiplicative.ofAdd k₂ = Multiplicative.ofAdd (k₁ + k₂)
  rw [← ofAdd_add]

private lemma of_zgen {G : Type u} [_root_.Group G] (k : ℤ) :
    Monoid.CoprodI.of (M := SingleFactor G) (i := false) (zgen.{u} k) =
      ((coprodSingleEquiv G) mixedIdentityGen) ^ k := by
  rw [← (coprodSingleEquiv G).symm.injective.eq_iff, map_zpow, MulEquiv.symm_apply_apply]
  change (Monoid.Coprod.inr (Multiplicative.ofAdd k) : G ∗ Multiplicative ℤ) =
    (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ)) : G ∗ Multiplicative ℤ) ^ k
  rw [← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one]

private def varMap {G : Type u} [_root_.Group G] (a₀ : G) (r : ℕ) (i : Fin r)
    : G ∗ Multiplicative ℤ :=
  mixedIdentityGen ^ ((i : ℤ) + 1) * Monoid.Coprod.inl a₀ * mixedIdentityGen *
    Monoid.Coprod.inl a₀⁻¹ * mixedIdentityGen ^ (-((i : ℤ) + 1))

private def embedMulti {G : Type u} [_root_.Group G] (a₀ : G) (r : ℕ) :
    G ∗ FreeGroup (Fin r) →* G ∗ Multiplicative ℤ :=
  Monoid.Coprod.lift Monoid.Coprod.inl (FreeGroup.lift (varMap a₀ r))

private def innerSylNeWord {G : Type u} [_root_.Group G] {a₀ : G} (ha₀ : a₀ ≠ 1) {r : ℕ} :
    ∀ s : List (Fin r × ℤ), s ≠ [] → FreeGroup.IsSyllableNormal s →
      Monoid.CoprodI.NeWord (SingleFactor G) true true
  | [], hne, _ => absurd rfl hne
  | [(_, m)], _, hs =>
    have hm : m ≠ 0 := (FreeGroup.isSyllableNormal_iff.mp hs).1 _ List.mem_cons_self
    ((Monoid.CoprodI.NeWord.singleton (M := SingleFactor G) (i := true) a₀ ha₀).append
      (by decide)
      (Monoid.CoprodI.NeWord.singleton (M := SingleFactor G) (i := false)
        (zgen.{u} m) (zgen_ne_one hm))).append
      (by decide)
      (Monoid.CoprodI.NeWord.singleton (M := SingleFactor G) (i := true) a₀⁻¹ (inv_ne_one.mpr ha₀))
  | (i, m) :: (j, n) :: rest, _, hs =>
    have hsp := FreeGroup.isSyllableNormal_iff.mp hs
    have hm : m ≠ 0 := hsp.1 (i, m) List.mem_cons_self
    have hij : i ≠ j := (List.isChain_cons_cons.mp hsp.2).1
    have hdiff : ((j : ℤ) + 1) - ((i : ℤ) + 1) ≠ 0 := by
      intro h
      apply hij
      exact Fin.ext (by omega)
    have hrest : FreeGroup.IsSyllableNormal ((j, n) :: rest) :=
      FreeGroup.isSyllableNormal_iff.mpr ⟨fun p hp ↦ hsp.1 p (.tail _ hp), hsp.2.tail⟩
    have hsingle : Monoid.CoprodI.NeWord (SingleFactor G) true true :=
      ((Monoid.CoprodI.NeWord.singleton (M := SingleFactor G) (i := true) a₀ ha₀).append
        (by decide)
        (Monoid.CoprodI.NeWord.singleton (M := SingleFactor G) (i := false)
          (zgen.{u} m) (zgen_ne_one hm))).append
        (by decide)
        (Monoid.CoprodI.NeWord.singleton (M := SingleFactor G) (i := true) a₀⁻¹
          (inv_ne_one.mpr ha₀))
    (hsingle.append (by decide)
      (Monoid.CoprodI.NeWord.singleton (M := SingleFactor G) (i := false)
        (zgen.{u} (((j : ℤ) + 1) - ((i : ℤ) + 1))) (zgen_ne_one hdiff))).append
      (by decide) (innerSylNeWord ha₀ ((j, n) :: rest) (List.cons_ne_nil _ _) hrest)

private lemma innerSylNeWord_prod {G : Type u} [_root_.Group G] {a₀ : G} (ha₀ : a₀ ≠ 1) {r : ℕ}
    (s : List (Fin r × ℤ)) (hne : s ≠ []) (hs : FreeGroup.IsSyllableNormal s) :
    (Monoid.CoprodI.of (M := SingleFactor G) (i := false)
        (zgen.{u} ((s.head hne).1 + 1))) *
      (innerSylNeWord ha₀ s hne hs).prod *
      (Monoid.CoprodI.of (M := SingleFactor G) (i := false)
        (zgen.{u} (-((s.getLast hne).1 + 1)))) =
      coprodSingleEquiv G (embedMulti a₀ r (Monoid.Coprod.inr (FreeGroup.syllableProd s))) := by
  have hvar (k : Fin r) (m : ℤ) :
      coprodSingleEquiv G (varMap a₀ r k) ^ m =
        Monoid.CoprodI.of (M := SingleFactor G) (i := false) (zgen.{u} ((k : ℤ) + 1)) *
          Monoid.CoprodI.of (M := SingleFactor G) (i := true) a₀ *
          Monoid.CoprodI.of (M := SingleFactor G) (i := false) (zgen.{u} m) *
          Monoid.CoprodI.of (M := SingleFactor G) (i := true) a₀⁻¹ *
          Monoid.CoprodI.of (M := SingleFactor G) (i := false) (zgen.{u} (-((k : ℤ) + 1))) := by
    have hinv_inl : (Monoid.Coprod.inl a₀ : G ∗ Multiplicative ℤ)⁻¹ = Monoid.Coprod.inl a₀⁻¹ :=
      (map_inv (Monoid.Coprod.inl : G →* G ∗ Multiplicative ℤ) a₀).symm
    have hconj :
        varMap a₀ r k =
          (mixedIdentityGen ^ ((k : ℤ) + 1) * Monoid.Coprod.inl a₀) *
            mixedIdentityGen *
            (mixedIdentityGen ^ ((k : ℤ) + 1) * Monoid.Coprod.inl a₀)⁻¹ := by
      rw [varMap, mul_inv_rev, hinv_inl, ← zpow_neg]
      simp only [mul_assoc]
    rw [← map_zpow, hconj, conj_zpow, map_mul, map_mul, map_inv, map_mul, map_zpow, map_zpow,
      mul_inv_rev]
    have hinl : coprodSingleEquiv G (Monoid.Coprod.inl a₀) =
        Monoid.CoprodI.of (M := SingleFactor G) (i := true) a₀ := rfl
    have hinl_inv : (Monoid.CoprodI.of (M := SingleFactor G) (i := true) a₀)⁻¹ =
        Monoid.CoprodI.of (M := SingleFactor G) (i := true) a₀⁻¹ :=
      (map_inv (Monoid.CoprodI.of (M := SingleFactor G) (i := true)) a₀).symm
    rw [hinl, hinl_inv, ← zpow_neg, ← of_zgen, ← of_zgen, ← of_zgen]
    simp only [mul_assoc]
  induction s with
  | nil => exact absurd rfl hne
  | cons p s ih =>
    rcases p with ⟨i, m⟩
    cases s with
    | nil =>
      simp only [innerSylNeWord, List.head_cons, List.getLast_singleton,
        Monoid.CoprodI.NeWord.append_prod, Monoid.CoprodI.NeWord.prod_singleton,
        Monoid.Coprod.lift_apply_inr, FreeGroup.syllableProd_cons, FreeGroup.syllableProd_nil,
        mul_one, embedMulti, map_zpow, FreeGroup.lift_apply_of]
      rw [hvar i m]
      simp only [mul_assoc]
    | cons q rest =>
      rcases q with ⟨j, n⟩
      have hsp := FreeGroup.isSyllableNormal_iff.mp hs
      have hrest : FreeGroup.IsSyllableNormal ((j, n) :: rest) :=
        FreeGroup.isSyllableNormal_iff.mpr ⟨fun x hx ↦ hsp.1 x (.tail _ hx), hsp.2.tail⟩
      have ih' := ih (List.cons_ne_nil _ _) hrest
      simp only [List.head_cons] at ih'
      have hsplit :
          Monoid.CoprodI.of (M := SingleFactor G) (i := false)
              (zgen.{u} (((j : ℤ) + 1) - ((i : ℤ) + 1))) =
            Monoid.CoprodI.of (M := SingleFactor G) (i := false) (zgen.{u} (-((i : ℤ) + 1))) *
              Monoid.CoprodI.of (M := SingleFactor G) (i := false) (zgen.{u} ((j : ℤ) + 1)) := by
        rw [← map_mul, zgen_mul, sub_eq_neg_add]
      have hlast :
          ((i, m) :: (j, n) :: rest).getLast hne =
            ((j, n) :: rest).getLast (List.cons_ne_nil _ _) := rfl
      simp only [innerSylNeWord, List.head_cons, hlast, Monoid.CoprodI.NeWord.append_prod,
        Monoid.CoprodI.NeWord.prod_singleton]
      rw [hsplit]
      have hassoc :
          Monoid.CoprodI.of (M := SingleFactor G) (i := false) (zgen.{u} ((i : ℤ) + 1)) *
            (Monoid.CoprodI.of (M := SingleFactor G) (i := true) a₀ *
              Monoid.CoprodI.of (M := SingleFactor G) (i := false) (zgen.{u} m) *
              Monoid.CoprodI.of (M := SingleFactor G) (i := true) a₀⁻¹ *
              (Monoid.CoprodI.of (M := SingleFactor G) (i := false) (zgen.{u} (-((i : ℤ) + 1))) *
                Monoid.CoprodI.of (M := SingleFactor G) (i := false) (zgen.{u} ((j : ℤ) + 1))) *
              (innerSylNeWord ha₀ ((j, n) :: rest) (List.cons_ne_nil _ _) hrest).prod) *
            Monoid.CoprodI.of (M := SingleFactor G) (i := false)
              (zgen.{u} (-((((j, n) :: rest).getLast (List.cons_ne_nil _ _)).1 + 1))) =
          (Monoid.CoprodI.of (M := SingleFactor G) (i := false) (zgen.{u} ((i : ℤ) + 1)) *
            Monoid.CoprodI.of (M := SingleFactor G) (i := true) a₀ *
            Monoid.CoprodI.of (M := SingleFactor G) (i := false) (zgen.{u} m) *
            Monoid.CoprodI.of (M := SingleFactor G) (i := true) a₀⁻¹ *
            Monoid.CoprodI.of (M := SingleFactor G) (i := false) (zgen.{u} (-((i : ℤ) + 1)))) *
          (Monoid.CoprodI.of (M := SingleFactor G) (i := false) (zgen.{u} ((j : ℤ) + 1)) *
            (innerSylNeWord ha₀ ((j, n) :: rest) (List.cons_ne_nil _ _) hrest).prod *
            Monoid.CoprodI.of (M := SingleFactor G) (i := false)
              (zgen.{u} (-((((j, n) :: rest).getLast (List.cons_ne_nil _ _)).1 + 1)))) := by
        simp only [mul_assoc]
      rw [hassoc, ← hvar i m, ih']
      simp [embedMulti, FreeGroup.syllableProd_cons]

private def outerSylNeWord {G : Type u} [_root_.Group G] {a₀ : G} (ha₀ : a₀ ≠ 1) {r : ℕ}
    (s : List (Fin r × ℤ)) (hne : s ≠ []) (hs : FreeGroup.IsSyllableNormal s) :
    Monoid.CoprodI.NeWord (SingleFactor G) false false :=
  ((Monoid.CoprodI.NeWord.singleton (M := SingleFactor G) (i := false)
      (zgen.{u} ((s.head hne).1 + 1)) (zgen_ne_one (by omega))).append
    (by decide) (innerSylNeWord ha₀ s hne hs)).append (by decide)
    (Monoid.CoprodI.NeWord.singleton (M := SingleFactor G) (i := false)
      (zgen.{u} (-((s.getLast hne).1 + 1))) (zgen_ne_one (by omega)))

private noncomputable def mapNeWord {G : Type u} [_root_.Group G] {a₀ : G} (ha₀ : a₀ ≠ 1) {r : ℕ} :
    ∀ {i j : Bool}, Monoid.CoprodI.NeWord (MultiFactor G r) i j →
      Monoid.CoprodI.NeWord (SingleFactor G) i j
  | true, true, .singleton g hg => Monoid.CoprodI.NeWord.singleton g hg
  | false, false, .singleton v hv =>
    let s := (FreeGroup.exists_isSyllableNormal v.down).choose
    have hs := (FreeGroup.exists_isSyllableNormal v.down).choose_spec.1
    have hsv := (FreeGroup.exists_isSyllableNormal v.down).choose_spec.2
    have hne : s ≠ [] := fun h0 ↦ hv (ULift.ext (by
      have hs0 : (FreeGroup.exists_isSyllableNormal v.down).choose = [] := h0
      rw [← hsv, hs0, FreeGroup.syllableProd_nil]; rfl))
    outerSylNeWord ha₀ s hne hs
  | _, _, .append w₁ hne w₂ => (mapNeWord ha₀ w₁).append hne (mapNeWord ha₀ w₂)

private lemma coprodMultiEquiv_symm_of_false {G : Type u} [_root_.Group G] (r : ℕ)
    (v : MultiFactor G r false) :
    (coprodMultiEquiv G r).symm (Monoid.CoprodI.of (M := MultiFactor G r) (i := false) v) =
      Monoid.Coprod.inr v.down := rfl

private lemma mapNeWord_prod {G : Type u} [_root_.Group G] {a₀ : G} (ha₀ : a₀ ≠ 1) {r : ℕ} :
    ∀ {i j : Bool} (W : Monoid.CoprodI.NeWord (MultiFactor G r) i j),
      (mapNeWord ha₀ W).prod =
        coprodSingleEquiv G (embedMulti a₀ r ((coprodMultiEquiv G r).symm W.prod))
  | true, true, .singleton g _ => by
    simp [mapNeWord, coprodMultiEquiv, coprodSingleEquiv, embedMulti]
  | false, false, .singleton v hv => by
    simp only [mapNeWord, outerSylNeWord, Monoid.CoprodI.NeWord.append_prod,
      Monoid.CoprodI.NeWord.prod_singleton]
    have hprod := innerSylNeWord_prod ha₀
      (FreeGroup.exists_isSyllableNormal v.down).choose
      (fun h0 ↦ hv (ULift.ext (by
        rw [← (FreeGroup.exists_isSyllableNormal v.down).choose_spec.2, h0,
          FreeGroup.syllableProd_nil]; rfl)))
      (FreeGroup.exists_isSyllableNormal v.down).choose_spec.1
    rw [hprod, coprodMultiEquiv_symm_of_false,
      (FreeGroup.exists_isSyllableNormal v.down).choose_spec.2]
  | _, _, .append w₁ hne w₂ => by
    simp only [mapNeWord, Monoid.CoprodI.NeWord.append_prod, map_mul]
    rw [mapNeWord_prod ha₀ w₁, mapNeWord_prod ha₀ w₂]

private lemma embedMulti_injective {G : Type u} [_root_.Group G] {a₀ : G} (ha₀ : a₀ ≠ 1) (r : ℕ) :
    Function.Injective (embedMulti a₀ r) := by
  classical
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hw_ne
  have hw' : coprodMultiEquiv G r w ≠ 1 :=
    fun h ↦ hw_ne ((coprodMultiEquiv G r).injective (h.trans (map_one _).symm))
  have hne : Monoid.CoprodI.Word.equiv (coprodMultiEquiv G r w) ≠ Monoid.CoprodI.Word.empty := by
    intro h
    apply hw'
    calc coprodMultiEquiv G r w
        = Monoid.CoprodI.Word.equiv.symm (Monoid.CoprodI.Word.equiv (coprodMultiEquiv G r w)) :=
          (Monoid.CoprodI.Word.equiv.symm_apply_apply _).symm
      _ = Monoid.CoprodI.Word.empty.prod := by rw [h]; rfl
      _ = 1 := Monoid.CoprodI.Word.prod_empty
  obtain ⟨i, j, W, hW⟩ := Monoid.CoprodI.NeWord.of_word _ hne
  have hW_prod : W.prod = coprodMultiEquiv G r w := by
    change W.toWord.prod = coprodMultiEquiv G r w
    rw [hW]
    exact Monoid.CoprodI.Word.equiv.left_inv _
  have hW_symm : (coprodMultiEquiv G r).symm W.prod = w := by
    rw [hW_prod, MulEquiv.symm_apply_apply]
  have hmap_ne : (mapNeWord ha₀ W).prod ≠ 1 := by
    intro h1
    have hword : (mapNeWord ha₀ W).toWord = Monoid.CoprodI.Word.empty := by
      have : (mapNeWord ha₀ W).toWord = Monoid.CoprodI.Word.equiv (mapNeWord ha₀ W).prod :=
        (Monoid.CoprodI.Word.equiv.apply_symm_apply _).symm
      have he : (1 : Monoid.CoprodI (SingleFactor G)) =
          Monoid.CoprodI.Word.equiv.symm Monoid.CoprodI.Word.empty :=
        Monoid.CoprodI.Word.prod_empty.symm
      rw [this, h1, he, Monoid.CoprodI.Word.equiv.apply_symm_apply]
    have hnil : (mapNeWord ha₀ W).toList = [] := congrArg Monoid.CoprodI.Word.toList hword
    exact (mapNeWord ha₀ W).toList_ne_nil hnil
  apply hmap_ne
  rw [mapNeWord_prod ha₀ W, hW_symm, hw, map_one]

private lemma mixedIdentityEval_embedMulti {G : Type u} [_root_.Group G] (a₀ : G) (r : ℕ)
    (w : G ∗ FreeGroup (Fin r)) (g : G) :
    mixedIdentityEval (embedMulti a₀ r w) g =
      mixedWordEval w (fun i ↦ g ^ ((i : ℤ) + 1) * a₀ * g * a₀⁻¹ * g ^ (-((i : ℤ) + 1))) := by
  have hcomp :
      (mixedIdentityEvalHom g).comp (embedMulti a₀ r) =
        mixedWordEvalHom (fun i : Fin r ↦
          g ^ ((i : ℤ) + 1) * a₀ * g * a₀⁻¹ * g ^ (-((i : ℤ) + 1))) := by
    apply Monoid.Coprod.hom_ext
    · ext a; simp [embedMulti]
    · apply FreeGroup.ext_hom
      intro i
      simp [embedMulti, varMap]
  exact DFunLike.congr_fun hcomp w

end EmbeddingFromMulti

section EquivTheorems

/-- If $G$ is single-variable mixed-identity-free, then every nontrivial multi-variable word in
$G ∗ F(\iota)$ has a nonvanishing evaluation `f : ι → G`. -/
theorem IsMixedIdentityFree.exists_multiEval_ne_one {G : Type*} {ι : Type*} [_root_.Group G]
    [IsMixedIdentityFree G] {w : G ∗ FreeGroup ι} (hw : w ≠ 1) :
    ∃ f : ι → G, mixedWordEval w f ≠ 1 := by
  have : Nontrivial G := IsMixedIdentityFree.nontrivial
  obtain ⟨a₀, ha₀⟩ := exists_ne (1 : G)
  obtain ⟨r, emb, w₀, hw₀⟩ := exists_fin_embedding_map_eq w
  have hw₀_ne : w₀ ≠ 1 := fun h1 ↦ hw (by rw [← hw₀, h1, map_one])
  have hemb_ne : embedMulti a₀ r w₀ ≠ 1 := fun h1 ↦
    hw₀_ne (embedMulti_injective ha₀ r (h1.trans (map_one _).symm))
  obtain ⟨g, hg⟩ := IsMixedIdentityFree.exists_eval_ne_one hemb_ne
  rw [mixedIdentityEval_embedMulti] at hg
  obtain ⟨f, hf⟩ := exists_comp_eq_of_injective emb
    (fun i ↦ g ^ ((i : ℤ) + 1) * a₀ * g * a₀⁻¹ * g ^ (-((i : ℤ) + 1)))
  refine ⟨f, ?_⟩
  rw [← hw₀, mixedWordEval_map_freeGroup, hf]
  exact hg

/-- Every $\iota$-variable mixed-identity-free group with nonempty variable set $\iota$ is
single-variable mixed-identity-free. -/
theorem IsMultiMixedIdentityFree.isMixedIdentityFree {G : Type*} {ι : Type*} [_root_.Group G]
    [Nonempty ι] (h : IsMultiMixedIdentityFree G ι) : IsMixedIdentityFree G := by
  classical
  rw [isMixedIdentityFree_iff_forall_ne_one]
  rw [isMultiMixedIdentityFree_iff_forall_ne_one] at h
  intro w hw
  let i₀ : ι := Classical.arbitrary ι
  let φ : G ∗ Multiplicative ℤ →* G ∗ FreeGroup ι :=
    Monoid.Coprod.map (MonoidHom.id G) (zpowersHom (FreeGroup ι) (FreeGroup.of i₀))
  let ψ : G ∗ FreeGroup ι →* G ∗ Multiplicative ℤ :=
    Monoid.Coprod.map (MonoidHom.id G) (FreeGroup.lift (fun _ ↦ Multiplicative.ofAdd (1 : ℤ)))
  have hretract : ψ.comp φ = MonoidHom.id (G ∗ Multiplicative ℤ) := by
    apply Monoid.Coprod.hom_ext
    · ext a; simp [φ, ψ]
    · apply MonoidHom.ext_mint
      simp [φ, ψ]
  have hφ_inj : Function.Injective φ :=
    Function.LeftInverse.injective (fun x ↦ DFunLike.congr_fun hretract x)
  have hφw : φ w ≠ 1 := fun h1 ↦ hw (hφ_inj (h1.trans (map_one φ).symm))
  obtain ⟨f, hf⟩ := h (φ w) hφw
  refine ⟨f i₀, ?_⟩
  have heval : (mixedWordEvalHom f).comp φ = mixedIdentityEvalHom (f i₀) := by
    apply Monoid.Coprod.hom_ext
    · ext a; simp [φ]
    · apply MonoidHom.ext_mint
      simp [φ]
  rw [mixedIdentityEval_def, ← DFunLike.congr_fun heval w]
  exact hf

/-- **Single-variable vs. multi-variable MIF equivalence**: for every group $G$ and every nonempty
index type $\iota$, $G$ is mixed-identity-free in one variable iff it is mixed-identity-free in
$\iota$ variables. -/
theorem isMixedIdentityFree_iff_isMultiMixedIdentityFree {G : Type*} {ι : Type*} [_root_.Group G]
    [Nonempty ι] : IsMixedIdentityFree G ↔ IsMultiMixedIdentityFree G ι :=
  ⟨fun h ↦ isMultiMixedIdentityFree_iff_forall_ne_one.mpr fun _ hw ↦
    @IsMixedIdentityFree.exists_multiEval_ne_one G ι _ h _ hw,
    IsMultiMixedIdentityFree.isMixedIdentityFree⟩

/-- If `AllMixedIdentitiesSingular G` holds for all finite arities `Fin r`, then every
multi-variable mixed identity of $G$ over *any* index type $\iota$ is singular. -/
theorem allMixedIdentitiesSingular_iff_forall_type.{u, v} {G : Type u} [_root_.Group G] :
    AllMixedIdentitiesSingular G ↔
      ∀ (ι : Type v) (w : G ∗ FreeGroup ι), IsMultiMixedIdentity w → IsSingularWord w := by
  refine ⟨fun h ι w hw ↦ ?_, fun h r w hw ↦ ?_⟩
  · obtain ⟨r, f, w₀, hw₀⟩ := exists_fin_embedding_map_eq w
    have hw₀_id : IsMultiMixedIdentity w₀ := by
      refine ⟨fun h1 ↦ hw.1 (by rw [← hw₀, h1, map_one]), fun g₀ ↦ ?_⟩
      obtain ⟨g, rfl⟩ := exists_comp_eq_of_injective f g₀
      rw [← mixedWordEval_map_freeGroup, hw₀]
      exact hw.2 g
    have hs₀ : IsSingularWord w₀ := h r w₀ hw₀_id
    rw [isSingularWord_iff] at hs₀ ⊢
    have hsnd :
        Monoid.Coprod.snd.comp (Monoid.Coprod.map (MonoidHom.id G) (FreeGroup.map f)) =
          (FreeGroup.map f).comp Monoid.Coprod.snd := by
      apply Monoid.Coprod.hom_ext <;> ext <;> simp
    calc Monoid.Coprod.snd w
        = Monoid.Coprod.snd (Monoid.Coprod.map (MonoidHom.id G) (FreeGroup.map f) w₀) := by
          rw [hw₀]
      _ = FreeGroup.map f (Monoid.Coprod.snd w₀) := DFunLike.congr_fun hsnd w₀
      _ = 1 := by rw [hs₀, map_one]
  · let e : Fin r ≃ ULift.{v} (Fin r) := Equiv.ulift.symm
    let φ : G ∗ FreeGroup (Fin r) →* G ∗ FreeGroup (ULift.{v} (Fin r)) :=
      Monoid.Coprod.map (MonoidHom.id G) (FreeGroup.map e)
    let ψ : G ∗ FreeGroup (ULift.{v} (Fin r)) →* G ∗ FreeGroup (Fin r) :=
      Monoid.Coprod.map (MonoidHom.id G) (FreeGroup.map e.symm)
    have hretract : ψ.comp φ = MonoidHom.id (G ∗ FreeGroup (Fin r)) := by
      apply Monoid.Coprod.hom_ext
      · ext a; simp [φ, ψ]
      · apply FreeGroup.ext_hom; intro i; simp [φ, ψ]
    have hφ_inj : Function.Injective φ :=
      Function.LeftInverse.injective (fun x ↦ DFunLike.congr_fun hretract x)
    have hw' : IsMultiMixedIdentity (φ w) := by
      refine ⟨fun h1 ↦ hw.1 (hφ_inj (h1.trans (map_one φ).symm)), fun f ↦ ?_⟩
      dsimp only [φ]
      rw [mixedWordEval_map_freeGroup]
      exact hw.2 (f ∘ e)
    have hsing := h (ULift.{v} (Fin r)) (φ w) hw'
    rw [isSingularWord_iff] at hsing ⊢
    have hsnd :
        Monoid.Coprod.snd.comp ψ = (FreeGroup.map e.symm).comp Monoid.Coprod.snd := by
      apply Monoid.Coprod.hom_ext <;> ext <;> simp [ψ]
    have hψw : ψ (φ w) = w := DFunLike.congr_fun hretract w
    calc Monoid.Coprod.snd w
        = Monoid.Coprod.snd (ψ (φ w)) := by rw [hψw]
      _ = FreeGroup.map e.symm (Monoid.Coprod.snd (φ w)) := DFunLike.congr_fun hsnd (φ w)
      _ = 1 := by rw [hsing, map_one]

/-- Every mixed-identity-free group satisfies `AllMixedIdentitiesSingular` vacuously. -/
theorem IsMixedIdentityFree.allMixedIdentitiesSingular {G : Type*} [_root_.Group G]
    [IsMixedIdentityFree G] : AllMixedIdentitiesSingular G := by
  intro r w hw
  rcases r with _ | r
  · rw [isSingularWord_iff]
    exact Subsingleton.eq_one _
  · exact absurd hw
      ((isMixedIdentityFree_iff_isMultiMixedIdentityFree (G := G) (ι := Fin (r + 1))).mp
        inferInstance w)

end EquivTheorems

end MultiVarEquiv

end Group

namespace MulEquiv

open _root_.PaperLib.Group

/-- Being $\iota$-variable mixed-identity-free is invariant under group isomorphism. -/
theorem isMultiMixedIdentityFree_iff {G H ι : Type*} [_root_.Group G] [_root_.Group H]
    (e : G ≃* H) : IsMultiMixedIdentityFree G ι ↔ IsMultiMixedIdentityFree H ι := by
  let E : G ∗ FreeGroup ι ≃* H ∗ FreeGroup ι := e.coprodCongr (.refl _)
  have heval (w : G ∗ FreeGroup ι) (f : ι → G) :
      mixedWordEval (E w) (e ∘ f) = e (mixedWordEval w f) := by
    have hcomp : (mixedWordEvalHom (e ∘ f)).comp E.toMonoidHom =
        e.toMonoidHom.comp (mixedWordEvalHom f) := by
      apply Monoid.Coprod.hom_ext
      · ext a; simp [E]
      · apply FreeGroup.ext_hom
        intro i; simp [E]
    exact DFunLike.congr_fun hcomp w
  have hid (w : G ∗ FreeGroup ι) : IsMultiMixedIdentity (E w) ↔ IsMultiMixedIdentity w := by
    simp only [isMultiMixedIdentity_iff, E.injective.ne_iff' (map_one _)]
    refine and_congr_right fun _ ↦ ⟨fun h f ↦ e.injective ?_, fun h f ↦ ?_⟩
    · simpa [heval] using h (e ∘ f)
    · have hf : e ∘ (e.symm ∘ f) = f := funext fun i ↦ e.apply_symm_apply (f i)
      have h1 := congrArg e (h (e.symm ∘ f))
      rw [map_one, ← heval, hf] at h1
      exact h1
  simp only [Group.isMultiMixedIdentityFree_iff]
  refine ⟨fun h w hw ↦ ?_, fun h w hw ↦ h _ ((hid w).mpr hw)⟩
  obtain ⟨u, rfl⟩ := E.surjective w
  exact h u ((hid u).mp hw)

/-- Having only singular mixed identities is invariant under group isomorphism. -/
theorem allMixedIdentitiesSingular_iff {G H : Type*} [_root_.Group G] [_root_.Group H]
    (e : G ≃* H) : AllMixedIdentitiesSingular G ↔ AllMixedIdentitiesSingular H := by
  let E (r : ℕ) : G ∗ FreeGroup (Fin r) ≃* H ∗ FreeGroup (Fin r) := e.coprodCongr (.refl _)
  have hsnd (r : ℕ) (w : G ∗ FreeGroup (Fin r)) :
      Monoid.Coprod.snd (E r w) = Monoid.Coprod.snd w := by
    have hcomp : Monoid.Coprod.snd.comp (E r).toMonoidHom = Monoid.Coprod.snd := by
      apply Monoid.Coprod.hom_ext <;> ext <;> simp [E]
    exact DFunLike.congr_fun hcomp w
  have heval (r : ℕ) (w : G ∗ FreeGroup (Fin r)) (f : Fin r → G) :
      mixedWordEval (E r w) (e ∘ f) = e (mixedWordEval w f) := by
    have hcomp : (mixedWordEvalHom (e ∘ f)).comp (E r).toMonoidHom =
        e.toMonoidHom.comp (mixedWordEvalHom f) := by
      apply Monoid.Coprod.hom_ext
      · ext a; simp [E]
      · apply FreeGroup.ext_hom; intro i; simp [E]
    exact DFunLike.congr_fun hcomp w
  constructor
  · intro h r w hw
    obtain ⟨u, rfl⟩ := (E r).surjective w
    have hu : IsMultiMixedIdentity u := by
      refine ⟨fun h1 ↦ hw.1 (h1 ▸ map_one _), fun f ↦ ?_⟩
      exact e.injective (by simpa [heval] using hw.2 (e ∘ f))
    rw [isSingularWord_iff, hsnd]
    exact h r u hu
  · intro h r u hu
    have hEu : IsMultiMixedIdentity (E r u) := by
      refine ⟨fun h1 ↦ hu.1 ((E r).injective (h1.trans (map_one _).symm)), fun f ↦ ?_⟩
      have hf : e ∘ (e.symm ∘ f) = f := funext fun i ↦ e.apply_symm_apply (f i)
      have h1 := congrArg e (hu.2 (e.symm ∘ f))
      rw [map_one, ← heval, hf] at h1
      exact h1
    rw [isSingularWord_iff, ← hsnd r u]
    exact h r (E r u) hEu

end MulEquiv

namespace MulAction

section Oligomorphic

/-- A group action `G ↷ Ω` is *oligomorphic* if the diagonal action on `Fin n → Ω` has finitely
many orbits for every `n : ℕ`. -/
class IsOligomorphic (G Ω : Type*) [_root_.Group G] [_root_.MulAction G Ω] : Prop where
  /-- For every `n : ℕ`, the quotient of `Fin n → Ω` by the diagonal `G`-orbit relation is finite.
  -/
  finite_orbit_quotient : ∀ n : ℕ, Finite (Quotient (_root_.MulAction.orbitRel G (Fin n → Ω)))

/-- Definitional unfolding of `PaperLib.MulAction.IsOligomorphic`. -/
theorem isOligomorphic_def (G Ω : Type*) [_root_.Group G] [_root_.MulAction G Ω] :
    IsOligomorphic G Ω = ∀ n : ℕ, Finite (Quotient (_root_.MulAction.orbitRel G (Fin n → Ω))) :=
  propext ⟨fun h ↦ h.finite_orbit_quotient, fun h ↦ ⟨h⟩⟩

/-- Propositional equivalence for `PaperLib.MulAction.IsOligomorphic`. -/
@[grind =]
theorem isOligomorphic_iff {G Ω : Type*} [_root_.Group G] [_root_.MulAction G Ω] :
    IsOligomorphic G Ω ↔ ∀ n : ℕ, Finite (Quotient (_root_.MulAction.orbitRel G (Fin n → Ω))) :=
  ⟨fun h ↦ h.finite_orbit_quotient, fun h ↦ ⟨h⟩⟩

/-- For an oligomorphic action `G ↷ Ω` and any `n : ℕ`,
`Quotient (MulAction.orbitRel G (Fin n → Ω))` is finite. -/
theorem IsOligomorphic.finite_quotient {G Ω : Type*} [_root_.Group G] [_root_.MulAction G Ω]
    [h : IsOligomorphic G Ω] (n : ℕ) :
    Finite (Quotient (_root_.MulAction.orbitRel G (Fin n → Ω))) :=
  h.finite_orbit_quotient n

/-- Oligomorphicity is invariant under equivariant bijections paired with group isomorphisms. -/
theorem isOligomorphic_congr {G₁ G₂ Ω₁ Ω₂ : Type*} [_root_.Group G₁] [_root_.Group G₂]
    [_root_.MulAction G₁ Ω₁] [_root_.MulAction G₂ Ω₂] (e : G₁ ≃* G₂) (f : Ω₁ ≃ Ω₂)
    (hf : ∀ (g : G₁) (x : Ω₁), f (g • x) = e g • f x) :
    IsOligomorphic G₁ Ω₁ ↔ IsOligomorphic G₂ Ω₂ := by
  have heq : ∀ n : ℕ,
      Quotient (_root_.MulAction.orbitRel G₁ (Fin n → Ω₁)) ≃
        Quotient (_root_.MulAction.orbitRel G₂ (Fin n → Ω₂)) := fun n ↦ by
    refine Quotient.congr (Equiv.piCongrRight fun _ ↦ f) fun x y ↦ ?_
    simp only [_root_.MulAction.orbitRel_apply, _root_.MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨g, hgy⟩
      refine ⟨e g, funext fun i ↦ ?_⟩
      have hi := congr_fun hgy i
      simpa [Equiv.piCongrRight_apply, hf] using congrArg f hi
    · rintro ⟨g₂, hg₂⟩
      refine ⟨e.symm g₂, funext fun i ↦ f.injective ?_⟩
      have hi := congr_fun hg₂ i
      simp only [Equiv.piCongrRight_apply, Pi.smul_apply] at hi
      have hgi := hf (e.symm g₂) (y i)
      rw [e.apply_symm_apply] at hgi
      exact hgi.trans hi
  simp only [isOligomorphic_iff]
  exact ⟨fun h n ↦ Finite.of_equiv _ (heq n), fun h n ↦ Finite.of_equiv _ (heq n).symm⟩

end Oligomorphic

end MulAction

namespace Group

universe u v

/-- **Conjecture 1 of Bodirsky, Schneider, and Thom (2024)**: every oligomorphic permutation group
acting faithfully on a countably infinite set has only singular mixed identities. -/
@[expose] def OligomorphicMixedIdentityConjecture : Prop :=
  ∀ (G : Type u) (Ω : Type v) [_root_.Group G] [_root_.MulAction G Ω] [FaithfulSMul G Ω]
    [Infinite Ω] [Countable Ω] [PaperLib.MulAction.IsOligomorphic G Ω],
    AllMixedIdentitiesSingular G

/-- Definitional unfolding of `PaperLib.Group.OligomorphicMixedIdentityConjecture`. -/
theorem oligomorphicMixedIdentityConjecture_def :
    OligomorphicMixedIdentityConjecture.{u, v} =
      (∀ (G : Type u) (Ω : Type v) [_root_.Group G] [_root_.MulAction G Ω] [FaithfulSMul G Ω]
        [Infinite Ω] [Countable Ω] [PaperLib.MulAction.IsOligomorphic G Ω],
        AllMixedIdentitiesSingular G) := rfl

/-- Propositional equivalence for `PaperLib.Group.OligomorphicMixedIdentityConjecture`. -/
@[grind =]
theorem oligomorphicMixedIdentityConjecture_iff :
    OligomorphicMixedIdentityConjecture.{u, v} ↔
      (∀ (G : Type u) (Ω : Type v) [_root_.Group G] [_root_.MulAction G Ω] [FaithfulSMul G Ω]
        [Infinite Ω] [Countable Ω] [PaperLib.MulAction.IsOligomorphic G Ω],
        AllMixedIdentitiesSingular G) := Iff.rfl

end Group

section Witnesses

/-- For every type `α`, the full symmetric group `Equiv.Perm α` acts oligomorphically on `α`. -/
instance Equiv.Perm.instIsOligomorphic (α : Type*) :
    PaperLib.MulAction.IsOligomorphic (_root_.Equiv.Perm α) α := by
  classical
  refine ⟨fun n ↦ ?_⟩
  let pat : (Fin n → α) → (Fin n → Fin n → Bool) := fun x i j ↦ decide (x i = x j)
  refine Finite.of_injective
    (Quotient.lift pat fun x y hxy ↦ ?_)
    (fun q₁ q₂ hq ↦ ?_)
  · obtain ⟨σ, hσ⟩ :=
      _root_.MulAction.mem_orbit_iff.mp ((_root_.MulAction.orbitRel_apply).mp hxy)
    ext i j
    have hi := congr_fun hσ i
    have hj := congr_fun hσ j
    simp [pat, _root_.Equiv.Perm.smul_def, ← hi, ← hj]
  · induction q₁ using Quotient.inductionOn with | h x =>
    induction q₂ using Quotient.inductionOn with | h y =>
    apply Quotient.sound
    change _root_.MulAction.orbitRel (_root_.Equiv.Perm α) (Fin n → α) x y
    rw [_root_.MulAction.orbitRel_apply, _root_.MulAction.mem_orbit_iff]
    have hpat : ∀ i j : Fin n, x i = x j ↔ y i = y j := fun i j ↦ by
      have hbij := congrFun (congrFun hq i) j
      simpa [pat] using hbij
    let Q := Quotient (Setoid.ker x)
    have : Finite Q := Finite.of_surjective _ Quotient.mk_surjective
    let ex : Q ↪ α :=
      ⟨Quotient.lift x fun _ _ h ↦ h, fun a b hab ↦ by
        induction a using Quotient.inductionOn with | h i =>
        induction b using Quotient.inductionOn with | h j =>
        exact Quotient.sound hab⟩
    let ey : Q ↪ α :=
      ⟨Quotient.lift y fun i j h ↦ (hpat i j).mp h, fun a b hab ↦ by
        induction a using Quotient.inductionOn with | h i =>
        induction b using Quotient.inductionOn with | h j =>
        exact Quotient.sound ((hpat i j).mpr hab)⟩
    obtain ⟨σ, hσ⟩ := _root_.Equiv.Perm.exists_smul_eq_embedding ey ex
    refine ⟨σ, funext fun i ↦ ?_⟩
    have hi := congrArg (fun e : Q ↪ α ↦ e ⟦i⟧) hσ
    change σ (y i) = x i at hi
    exact hi

/-- Every nonabelian free group `FreeGroup α` (`Nontrivial α`) is multi-variable
mixed-identity-free over every index type `ι`. -/
theorem Group.isMultiMixedIdentityFree_freeGroup {α ι : Type*} [Nontrivial α] :
    Group.IsMultiMixedIdentityFree (FreeGroup α) ι :=
  Group.isMultiMixedIdentityFree_iff_forall_ne_one.mpr fun _ hw ↦
    @Group.IsMixedIdentityFree.exists_multiEval_ne_one _ ι _
      Group.isMixedIdentityFree_freeGroup _ hw

/-- No nontrivial abelian group is multi-variable mixed-identity-free over any nonempty index
type. -/
theorem Group.not_isMultiMixedIdentityFree_of_abelian {G ι : Type*} [_root_.Group G]
    [IsMulCommutative G] [Nontrivial G] [Nonempty ι] :
    ¬ Group.IsMultiMixedIdentityFree G ι := by
  intro h
  exact Group.not_isMixedIdentityFree_of_abelian
    ((Group.isMixedIdentityFree_iff_isMultiMixedIdentityFree (G := G) (ι := ι)).mpr h)

/-- No abelian group satisfies `PaperLib.Group.AllMixedIdentitiesSingular` (the commutator
`⁅x₀, x₁⁆` is a non-singular mixed identity in two variables). -/
theorem Group.not_allMixedIdentitiesSingular_of_abelian {G : Type*} [_root_.Group G]
    [IsMulCommutative G] : ¬ Group.AllMixedIdentitiesSingular G := by
  intro h
  let w : G ∗ FreeGroup (Fin 2) :=
    ⁅(Monoid.Coprod.inr (FreeGroup.of (0 : Fin 2)) : G ∗ FreeGroup (Fin 2)),
      (Monoid.Coprod.inr (FreeGroup.of (1 : Fin 2)) : G ∗ FreeGroup (Fin 2))⁆
  have hw_ne : w ≠ 1 := by
    intro h1
    have hsnd : Monoid.Coprod.snd w = 1 := by rw [h1, map_one]
    have hcomm : ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆ = 1 := by
      simpa [w, map_commutatorElement] using hsnd
    have hc : Commute (FreeGroup.of (0 : Fin 2)) (FreeGroup.of (1 : Fin 2)) :=
      commutatorElement_eq_one_iff_commute.mp hcomm
    have h01 : (0 : Fin 2) = 1 := FreeGroup.eq_of_commute_of_of hc
    exact Fin.zero_ne_one h01
  have hw_id : Group.IsMultiMixedIdentity w :=
    ⟨hw_ne, fun f ↦ by simp [w, commutatorElement_def, mul_comm' (f 0) (f 1)]⟩
  have hsing := h 2 w hw_id
  rw [Group.isSingularWord_iff] at hsing
  have hcomm : ⁅FreeGroup.of (0 : Fin 2), FreeGroup.of (1 : Fin 2)⁆ = 1 := by
    simpa [w, map_commutatorElement] using hsing
  exact Fin.zero_ne_one
    (FreeGroup.eq_of_commute_of_of (commutatorElement_eq_one_iff_commute.mp hcomm))

/-- The regular action of `Multiplicative ℤ` on `ℤ` (`vadd` via `Multiplicative.toAdd`) is not
oligomorphic: pairs `(0, k)` for `k : ℤ` lie in infinitely many distinct orbits. -/
theorem Int.not_isOligomorphic_vadd :
    ¬ PaperLib.MulAction.IsOligomorphic (Multiplicative ℤ) ℤ := by
  intro h
  have hfin := h.finite_orbit_quotient 2
  let φ : ℤ → Quotient (_root_.MulAction.orbitRel (Multiplicative ℤ) (Fin 2 → ℤ)) :=
    fun k ↦ Quotient.mk _ ![0, k]
  have hinj : Function.Injective φ := fun k₁ k₂ hk ↦ by
    have horb := Quotient.exact hk
    obtain ⟨g, hg⟩ :=
      _root_.MulAction.mem_orbit_iff.mp ((_root_.MulAction.orbitRel_apply).mp horb)
    have h0 : g.toAdd + 0 = 0 := congrFun hg 0
    have h1 : g.toAdd + k₂ = k₁ := congrFun hg 1
    omega
  exact Infinite.not_finite (Finite.of_injective φ hinj)

end Witnesses

end PaperLib
