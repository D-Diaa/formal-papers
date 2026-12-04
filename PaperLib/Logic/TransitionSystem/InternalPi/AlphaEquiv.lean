module

public import PaperLib.Logic.TransitionSystem.InternalPi.Syntax
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.EquivFin

/-!
# Polyadic Internal π-Calculus: α-Equivalence

This module formalizes α-equivalence for processes and name-parametrized abstractions of the
polyadic internal π-calculus (πI) via nominal permutations:

- `InternalPi.BindAlpha`: generic binder-equivalence combinator relating list-abstracted processes
  `(bs₁) P₁` and `(bs₂) P₂` modulo an underlying process relation `R`.
- `InternalPi.Proc.EquivAlpha`: inductive α-equivalence relation `P₁ ≡_α P₂` on processes, proved
  to be an equivariant equivalence relation preserving structural size (`Proc.size`) and free
  names (`Proc.fn`), together with fresh-name swap and inversion characterizations.
- `InternalPi.AbsEquivAlpha`: α-equivalence `(xs) P ≡_α (ys) Q` for list-abstracted processes,
  proved to be an equivariant equivalence preserving arity, duplicate-freeness, structural size,
  and free names, together with fresh-binder witness characterizations over infinite name types.

All results are proved under standard Lean axioms.
-/

public section

namespace InternalPi

universe u v

private theorem list_toFinset_map {α : Type*} {β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (l : List α) : (l.map f).toFinset = l.toFinset.image f := by
  ext x; simp

private theorem finset_sdiff_image_eq {Name : Type u} [DecidableEq Name]
    (π : Equiv.Perm Name) (S T : Finset Name) (hfix : ∀ x ∈ S \ T, π x = x) :
    S.image π \ T.image π = S \ T := by
  rw [← Finset.image_sdiff S T π.injective]
  ext y
  simp only [Finset.mem_image]
  exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ (hfix x hx).symm ▸ hx, fun hy => ⟨y, hy, hfix y hy⟩⟩

private theorem conj_fix_image {Name : Type u} [DecidableEq Name]
    (σ π : Equiv.Perm Name) {S : Finset Name} (hfix : ∀ x ∈ S, π x = x) :
    ∀ y ∈ S.image σ, (σ * π * σ⁻¹) y = y := by
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
  simp [hfix x hx]

/-! ### Generic Binder Equivalence -/

/-- Generic binder-equivalence combinator: two list-abstracted processes `(bs₁) P₁` and
`(bs₂) P₂` are related modulo a relation `R` when a permutation maps `bs₁` to `bs₂`, fixes
the free names of `(bs₁) P₁` pointwise, and relates `P₁.perm π` to `P₂` under `R`. -/
def BindAlpha {Name : Type u} {Const : Type v} [DecidableEq Name]
    (R : Proc Name Const → Proc Name Const → Prop)
    (bs₁ : List Name) (P₁ : Proc Name Const)
    (bs₂ : List Name) (P₂ : Proc Name Const) : Prop :=
  ∃ π : Equiv.Perm Name,
    bs₁.map π = bs₂ ∧
    (∀ x ∈ P₁.fn \ bs₁.toFinset, π x = x) ∧
    R (P₁.perm π) P₂

/-- Definitional expansion of `BindAlpha`. -/
lemma bindAlpha_def {Name : Type u} {Const : Type v} [DecidableEq Name]
    (R : Proc Name Const → Proc Name Const → Prop)
    (bs₁ : List Name) (P₁ : Proc Name Const)
    (bs₂ : List Name) (P₂ : Proc Name Const) :
    BindAlpha R bs₁ P₁ bs₂ P₂ =
      ∃ π : Equiv.Perm Name,
        bs₁.map π = bs₂ ∧
        (∀ x ∈ P₁.fn \ bs₁.toFinset, π x = x) ∧
        R (P₁.perm π) P₂ := by rfl

/-- Unfolding lemma for `BindAlpha`. -/
theorem bindAlpha_iff {Name : Type u} {Const : Type v} [DecidableEq Name]
    (R : Proc Name Const → Proc Name Const → Prop)
    (bs₁ : List Name) (P₁ : Proc Name Const)
    (bs₂ : List Name) (P₂ : Proc Name Const) :
    BindAlpha R bs₁ P₁ bs₂ P₂ ↔
      ∃ π : Equiv.Perm Name,
        bs₁.map π = bs₂ ∧
        (∀ x ∈ P₁.fn \ bs₁.toFinset, π x = x) ∧
        R (P₁.perm π) P₂ :=
  Iff.rfl

namespace BindAlpha

variable {Name : Type u} {Const : Type v} [DecidableEq Name]

/-- Monotonicity of `BindAlpha` in the underlying process relation. -/
theorem mono {R₁ R₂ : Proc Name Const → Proc Name Const → Prop}
    (hR : ∀ P Q, R₁ P Q → R₂ P Q) {bs₁ bs₂ : List Name} {P₁ P₂ : Proc Name Const}
    (h : BindAlpha R₁ bs₁ P₁ bs₂ P₂) : BindAlpha R₂ bs₁ P₁ bs₂ P₂ := by
  rcases (bindAlpha_iff R₁ bs₁ P₁ bs₂ P₂).mp h with ⟨π, hmap, hfix, hbody⟩
  exact (bindAlpha_iff R₂ bs₁ P₁ bs₂ P₂).mpr ⟨π, hmap, hfix, hR _ _ hbody⟩

/-- Binder-equivalent abstractions have parameter lists of equal length. -/
theorem length_eq {R : Proc Name Const → Proc Name Const → Prop}
    {bs₁ bs₂ : List Name} {P₁ P₂ : Proc Name Const} (h : BindAlpha R bs₁ P₁ bs₂ P₂) :
    bs₁.length = bs₂.length := by
  rcases (bindAlpha_iff R bs₁ P₁ bs₂ P₂).mp h with ⟨π, hmap, _, _⟩
  rw [← hmap, List.length_map]

/-- Binder-equivalent abstractions preserve duplicate-freeness of parameter lists. -/
theorem nodup_iff {R : Proc Name Const → Proc Name Const → Prop}
    {bs₁ bs₂ : List Name} {P₁ P₂ : Proc Name Const} (h : BindAlpha R bs₁ P₁ bs₂ P₂) :
    bs₁.Nodup ↔ bs₂.Nodup := by
  rcases (bindAlpha_iff R bs₁ P₁ bs₂ P₂).mp h with ⟨π, hmap, _, _⟩
  rw [← hmap, List.nodup_map_iff π.injective]

end BindAlpha

/-! ### Process α-Equivalence -/

/-- α-equivalence on internal π-calculus processes. -/
inductive Proc.EquivAlpha {Name : Type u} {Const : Type v} [DecidableEq Name] :
    Proc Name Const → Proc Name Const → Prop
  | nil : Proc.EquivAlpha .nil .nil
  | inp {a : Name} {bs₁ bs₂ : List Name} {P₁ P₂ : Proc Name Const}
      (π : Equiv.Perm Name)
      (hmap : bs₁.map π = bs₂)
      (hfix : ∀ x ∈ P₁.fn \ bs₁.toFinset, π x = x)
      (hbody : Proc.EquivAlpha (P₁.perm π) P₂) :
      Proc.EquivAlpha (.inp a bs₁ P₁) (.inp a bs₂ P₂)
  | bout {a : Name} {bs₁ bs₂ : List Name} {P₁ P₂ : Proc Name Const}
      (π : Equiv.Perm Name)
      (hmap : bs₁.map π = bs₂)
      (hfix : ∀ x ∈ P₁.fn \ bs₁.toFinset, π x = x)
      (hbody : Proc.EquivAlpha (P₁.perm π) P₂) :
      Proc.EquivAlpha (.bout a bs₁ P₁) (.bout a bs₂ P₂)
  | res {a b : Name} {P₁ P₂ : Proc Name Const}
      (π : Equiv.Perm Name)
      (hmap : π a = b)
      (hfix : ∀ x ∈ P₁.fn.erase a, π x = x)
      (hbody : Proc.EquivAlpha (P₁.perm π) P₂) :
      Proc.EquivAlpha (.res a P₁) (.res b P₂)
  | par {P₁ P₂ Q₁ Q₂ : Proc Name Const}
      (hP : Proc.EquivAlpha P₁ P₂) (hQ : Proc.EquivAlpha Q₁ Q₂) :
      Proc.EquivAlpha (.par P₁ Q₁) (.par P₂ Q₂)
  | rep {a : Name} {bs₁ bs₂ : List Name} {P₁ P₂ : Proc Name Const}
      (π : Equiv.Perm Name)
      (hmap : bs₁.map π = bs₂)
      (hfix : ∀ x ∈ P₁.fn \ bs₁.toFinset, π x = x)
      (hbody : Proc.EquivAlpha (P₁.perm π) P₂) :
      Proc.EquivAlpha (.rep a bs₁ P₁) (.rep a bs₂ P₂)
  | conApp (k : Const) (args : List Name) :
      Proc.EquivAlpha (.conApp k args) (.conApp k args)

namespace Proc.EquivAlpha

variable {Name : Type u} {Const : Type v} [DecidableEq Name]

/-- α-equivalent processes have the same structural size. -/
theorem size_eq {P₁ P₂ : Proc Name Const} (h : EquivAlpha P₁ P₂) : P₁.size = P₂.size := by
  induction h with
  | nil => rfl
  | inp _ _ _ _ ih => simpa using ih
  | bout _ _ _ _ ih => simpa using ih
  | res _ _ _ _ ih => simpa using ih
  | par _ _ ihP ihQ => simp [ihP, ihQ]
  | rep _ _ _ _ ih => simpa using ih
  | conApp _ _ => rfl

/-- α-equivalent processes have the same free names. -/
theorem fn_eq {P₁ P₂ : Proc Name Const} (h : EquivAlpha P₁ P₂) : P₁.fn = P₂.fn := by
  induction h with
  | nil => rfl
  | inp π hmap hfix _ ih =>
    simp only [fn_inp]
    rw [← ih, fn_perm, ← hmap, list_toFinset_map, finset_sdiff_image_eq π _ _ hfix]
  | bout π hmap hfix _ ih =>
    simp only [fn_bout]
    rw [← ih, fn_perm, ← hmap, list_toFinset_map, finset_sdiff_image_eq π _ _ hfix]
  | res π hmap hfix _ ih =>
    simp only [fn_res]
    rw [← ih, fn_perm, ← hmap, ← Finset.image_erase π.injective]
    ext y
    simp only [Finset.mem_image]
    exact ⟨fun hy => ⟨y, hy, hfix y hy⟩, fun ⟨x, hx, hxy⟩ => hxy ▸ (hfix x hx).symm ▸ hx⟩
  | par _ _ ihP ihQ => simp [ihP, ihQ]
  | rep π hmap hfix _ ih =>
    simp only [fn_rep]
    rw [← ih, fn_perm, ← hmap, list_toFinset_map, finset_sdiff_image_eq π _ _ hfix]
  | conApp _ _ => rfl

/-- Equivariance of α-equivalence under arbitrary name permutations. -/
theorem perm (σ : Equiv.Perm Name) {P₁ P₂ : Proc Name Const} (h : EquivAlpha P₁ P₂) :
    EquivAlpha (P₁.perm σ) (P₂.perm σ) := by
  have hconj : ∀ π : Equiv.Perm Name, σ * π * σ⁻¹ * σ = σ * π := fun π => by
    simp [mul_assoc]
  have hcomp : ∀ π : Equiv.Perm Name, (⇑(σ * π * σ⁻¹) ∘ ⇑σ) = (⇑σ ∘ ⇑π) := fun π => by
    funext x; simp
  induction h with
  | nil => rw [perm_nil]; exact .nil
  | inp π hmap hfix _ ih =>
    rw [perm_inp, perm_inp]
    refine .inp (σ * π * σ⁻¹) ?_ ?_ ?_
    · rw [List.map_map, hcomp π, ← List.map_map, hmap]
    · intro y hy
      rw [fn_perm, list_toFinset_map, ← Finset.image_sdiff _ _ σ.injective] at hy
      exact conj_fix_image σ π hfix y hy
    · rw [perm_mul, hconj π, ← perm_mul]; exact ih
  | bout π hmap hfix _ ih =>
    rw [perm_bout, perm_bout]
    refine .bout (σ * π * σ⁻¹) ?_ ?_ ?_
    · rw [List.map_map, hcomp π, ← List.map_map, hmap]
    · intro y hy
      rw [fn_perm, list_toFinset_map, ← Finset.image_sdiff _ _ σ.injective] at hy
      exact conj_fix_image σ π hfix y hy
    · rw [perm_mul, hconj π, ← perm_mul]; exact ih
  | res π hmap hfix _ ih =>
    rw [perm_res, perm_res]
    refine .res (σ * π * σ⁻¹) (by simp [hmap]) ?_ ?_
    · intro y hy
      rw [fn_perm, ← Finset.image_erase σ.injective] at hy
      exact conj_fix_image σ π hfix y hy
    · rw [perm_mul, hconj π, ← perm_mul]; exact ih
  | par _ _ ihP ihQ => rw [perm_par, perm_par]; exact .par ihP ihQ
  | rep π hmap hfix _ ih =>
    rw [perm_rep, perm_rep]
    refine .rep (σ * π * σ⁻¹) ?_ ?_ ?_
    · rw [List.map_map, hcomp π, ← List.map_map, hmap]
    · intro y hy
      rw [fn_perm, list_toFinset_map, ← Finset.image_sdiff _ _ σ.injective] at hy
      exact conj_fix_image σ π hfix y hy
    · rw [perm_mul, hconj π, ← perm_mul]; exact ih
  | conApp k args => rw [perm_conApp]; exact .conApp k (args.map σ)

/-- Equivalence form of equivariance for process α-equivalence. -/
@[simp] theorem perm_iff (σ : Equiv.Perm Name) (P₁ P₂ : Proc Name Const) :
    EquivAlpha (P₁.perm σ) (P₂.perm σ) ↔ EquivAlpha P₁ P₂ :=
  ⟨fun h => by simpa using h.perm σ⁻¹, fun h => h.perm σ⟩

/-- Reflexivity of α-equivalence. -/
theorem refl (P : Proc Name Const) : EquivAlpha P P := by
  induction P with
  | nil => exact .nil
  | inp _ _ _ ih => exact .inp 1 (by simp) (fun _ _ => rfl) (by simpa using ih)
  | bout _ _ _ ih => exact .bout 1 (by simp) (fun _ _ => rfl) (by simpa using ih)
  | res _ _ ih => exact .res 1 rfl (fun _ _ => rfl) (by simpa using ih)
  | par _ _ ihP ihQ => exact .par ihP ihQ
  | rep _ _ _ ih => exact .rep 1 (by simp) (fun _ _ => rfl) (by simpa using ih)
  | conApp k args => exact .conApp k args

/-- Symmetry of α-equivalence. -/
theorem symm {P₁ P₂ : Proc Name Const} (h : EquivAlpha P₁ P₂) : EquivAlpha P₂ P₁ := by
  induction h with
  | nil => exact .nil
  | @inp a bs₁ bs₂ P₁ P₂ π hmap hfix hbody ih =>
    have hfn : P₂.fn \ bs₂.toFinset = P₁.fn \ bs₁.toFinset := by
      rw [← hbody.fn_eq, fn_perm, ← hmap, list_toFinset_map, finset_sdiff_image_eq π _ _ hfix]
    refine .inp π⁻¹ (by rw [← hmap, List.map_map]; simp) (fun x hx => ?_)
      (by simpa using ih.perm π⁻¹)
    exact Equiv.Perm.inv_eq_iff_eq.mpr (hfix x (hfn ▸ hx)).symm
  | @bout a bs₁ bs₂ P₁ P₂ π hmap hfix hbody ih =>
    have hfn : P₂.fn \ bs₂.toFinset = P₁.fn \ bs₁.toFinset := by
      rw [← hbody.fn_eq, fn_perm, ← hmap, list_toFinset_map, finset_sdiff_image_eq π _ _ hfix]
    refine .bout π⁻¹ (by rw [← hmap, List.map_map]; simp) (fun x hx => ?_)
      (by simpa using ih.perm π⁻¹)
    exact Equiv.Perm.inv_eq_iff_eq.mpr (hfix x (hfn ▸ hx)).symm
  | @res a b P₁ P₂ π hmap hfix hbody ih =>
    have hfn : P₂.fn.erase b = P₁.fn.erase a := by
      rw [← hbody.fn_eq, fn_perm, ← hmap, ← Finset.image_erase π.injective]
      ext y; simp only [Finset.mem_image]
      exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ (hfix x hx).symm ▸ hx, fun hy => ⟨y, hy, hfix y hy⟩⟩
    refine .res π⁻¹ (Equiv.Perm.inv_eq_iff_eq.mpr hmap.symm) (fun x hx => ?_)
      (by simpa using ih.perm π⁻¹)
    exact Equiv.Perm.inv_eq_iff_eq.mpr (hfix x (hfn ▸ hx)).symm
  | par _ _ ihP ihQ => exact .par ihP ihQ
  | @rep a bs₁ bs₂ P₁ P₂ π hmap hfix hbody ih =>
    have hfn : P₂.fn \ bs₂.toFinset = P₁.fn \ bs₁.toFinset := by
      rw [← hbody.fn_eq, fn_perm, ← hmap, list_toFinset_map, finset_sdiff_image_eq π _ _ hfix]
    refine .rep π⁻¹ (by rw [← hmap, List.map_map]; simp) (fun x hx => ?_)
      (by simpa using ih.perm π⁻¹)
    exact Equiv.Perm.inv_eq_iff_eq.mpr (hfix x (hfn ▸ hx)).symm
  | conApp k args => exact .conApp k args

/-- Transitivity of α-equivalence. -/
theorem trans {P₁ P₂ P₃ : Proc Name Const}
    (h₁ : EquivAlpha P₁ P₂) (h₂ : EquivAlpha P₂ P₃) : EquivAlpha P₁ P₃ := by
  induction h₁ generalizing P₃ with
  | nil => exact h₂
  | @inp a bs₁ bs₂ P₁ P₂ π₁ hmap₁ hfix₁ hbody₁ ih =>
    cases h₂ with
    | inp π₂ hmap₂ hfix₂ hbody₂ =>
      have hfn : P₁.fn \ bs₁.toFinset = P₂.fn \ bs₂.toFinset := by
        rw [← hbody₁.fn_eq, fn_perm, ← hmap₁, list_toFinset_map, finset_sdiff_image_eq π₁ _ _ hfix₁]
      refine .inp (π₂ * π₁) (by rw [← hmap₂, ← hmap₁, List.map_map]; rfl) (fun x hx => ?_) ?_
      · simp only [Equiv.Perm.coe_mul, Function.comp_apply, hfix₁ x hx]
        exact hfix₂ x (hfn ▸ hx)
      · have hstep := ih (by simpa using hbody₂.perm π₂⁻¹)
        simpa [perm_mul] using hstep.perm π₂
  | @bout a bs₁ bs₂ P₁ P₂ π₁ hmap₁ hfix₁ hbody₁ ih =>
    cases h₂ with
    | bout π₂ hmap₂ hfix₂ hbody₂ =>
      have hfn : P₁.fn \ bs₁.toFinset = P₂.fn \ bs₂.toFinset := by
        rw [← hbody₁.fn_eq, fn_perm, ← hmap₁, list_toFinset_map, finset_sdiff_image_eq π₁ _ _ hfix₁]
      refine .bout (π₂ * π₁) (by rw [← hmap₂, ← hmap₁, List.map_map]; rfl) (fun x hx => ?_) ?_
      · simp only [Equiv.Perm.coe_mul, Function.comp_apply, hfix₁ x hx]
        exact hfix₂ x (hfn ▸ hx)
      · have hstep := ih (by simpa using hbody₂.perm π₂⁻¹)
        simpa [perm_mul] using hstep.perm π₂
  | @res a b P₁ P₂ π₁ hmap₁ hfix₁ hbody₁ ih =>
    cases h₂ with
    | res π₂ hmap₂ hfix₂ hbody₂ =>
      have hfn : P₁.fn.erase a = P₂.fn.erase b := by
        rw [← hbody₁.fn_eq, fn_perm, ← hmap₁, ← Finset.image_erase π₁.injective]
        ext y; simp only [Finset.mem_image]
        exact ⟨fun hy => ⟨y, hy, hfix₁ y hy⟩, fun ⟨x, hx, hxy⟩ => hxy ▸ (hfix₁ x hx).symm ▸ hx⟩
      refine .res (π₂ * π₁) (by simp [hmap₁, hmap₂]) (fun x hx => ?_) ?_
      · simp only [Equiv.Perm.coe_mul, Function.comp_apply, hfix₁ x hx]
        exact hfix₂ x (hfn ▸ hx)
      · have hstep := ih (by simpa using hbody₂.perm π₂⁻¹)
        simpa [perm_mul] using hstep.perm π₂
  | par _ _ ihP ihQ =>
    cases h₂ with | par hP₂ hQ₂ => exact .par (ihP hP₂) (ihQ hQ₂)
  | @rep a bs₁ bs₂ P₁ P₂ π₁ hmap₁ hfix₁ hbody₁ ih =>
    cases h₂ with
    | rep π₂ hmap₂ hfix₂ hbody₂ =>
      have hfn : P₁.fn \ bs₁.toFinset = P₂.fn \ bs₂.toFinset := by
        rw [← hbody₁.fn_eq, fn_perm, ← hmap₁, list_toFinset_map, finset_sdiff_image_eq π₁ _ _ hfix₁]
      refine .rep (π₂ * π₁) (by rw [← hmap₂, ← hmap₁, List.map_map]; rfl) (fun x hx => ?_) ?_
      · simp only [Equiv.Perm.coe_mul, Function.comp_apply, hfix₁ x hx]
        exact hfix₂ x (hfn ▸ hx)
      · have hstep := ih (by simpa using hbody₂.perm π₂⁻¹)
        simpa [perm_mul] using hstep.perm π₂
  | conApp _ _ => exact h₂

/-- `Proc.EquivAlpha` is an equivalence relation. -/
theorem equivalence : Equivalence (EquivAlpha (Name := Name) (Const := Const)) :=
  ⟨refl, symm, trans⟩

/-- A permutation fixing all free names of `P` pointwise yields a process α-equivalent to `P`. -/
theorem perm_of_eqOn_fn {P : Proc Name Const} {π : Equiv.Perm Name}
    (hfix : ∀ x ∈ P.fn, π x = x) : EquivAlpha (P.perm π) P := by
  induction P with
  | nil => rw [perm_nil]; exact .nil
  | inp a bs P _ =>
    have ha : π a = a := hfix a (by simp)
    have hbody : ∀ x ∈ P.fn \ bs.toFinset, π x = x := fun x hx => hfix x (by simp [hx])
    rw [perm_inp, ha]
    refine .inp π⁻¹ (by simp [List.map_map]) (fun y hy => ?_) (by simpa using refl P)
    rw [fn_perm, list_toFinset_map, ← Finset.image_sdiff _ _ π.injective] at hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    simpa [Equiv.Perm.coe_inv] using (hbody x hx).symm
  | bout a bs P _ =>
    have ha : π a = a := hfix a (by simp)
    have hbody : ∀ x ∈ P.fn \ bs.toFinset, π x = x := fun x hx => hfix x (by simp [hx])
    rw [perm_bout, ha]
    refine .bout π⁻¹ (by simp [List.map_map]) (fun y hy => ?_) (by simpa using refl P)
    rw [fn_perm, list_toFinset_map, ← Finset.image_sdiff _ _ π.injective] at hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    simpa [Equiv.Perm.coe_inv] using (hbody x hx).symm
  | res a P _ =>
    have hbody : ∀ x ∈ P.fn.erase a, π x = x := fun x hx => hfix x (by simpa using hx)
    rw [perm_res]
    refine .res π⁻¹ (by simp) (fun y hy => ?_) (by simpa using refl P)
    rw [fn_perm, ← Finset.image_erase π.injective] at hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    simpa [Equiv.Perm.coe_inv] using (hbody x hx).symm
  | par P Q ihP ihQ =>
    rw [perm_par]
    exact .par (ihP fun x hx => hfix x (by simp [hx])) (ihQ fun x hx => hfix x (by simp [hx]))
  | rep a bs P _ =>
    have ha : π a = a := hfix a (by simp)
    have hbody : ∀ x ∈ P.fn \ bs.toFinset, π x = x := fun x hx => hfix x (by simp [hx])
    rw [perm_rep, ha]
    refine .rep π⁻¹ (by simp [List.map_map]) (fun y hy => ?_) (by simpa using refl P)
    rw [fn_perm, list_toFinset_map, ← Finset.image_sdiff _ _ π.injective] at hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    simpa [Equiv.Perm.coe_inv] using (hbody x hx).symm
  | conApp k args =>
    have hfix' : ∀ x ∈ args, π x = x := fun x hx => hfix x (by simpa using hx)
    have hmap : args.map π = args := by
      clear hfix
      induction args with
      | nil => rfl
      | cons x xs ih => simp [hfix' x (by simp), ih (fun y hy => hfix' y (by simp [hy]))]
    rw [perm_conApp, hmap]
    exact .conApp k args

/-- Swapping a restricted name with a name not free in `(ν a) P` preserves α-equivalence. -/
theorem res_swap_fresh' {a c : Name} {P : Proc Name Const} (hc : c ∉ P.fn.erase a) :
    EquivAlpha (.res a P) (.res c (P.perm (Equiv.swap a c))) := by
  refine .res (Equiv.swap a c) (Equiv.swap_apply_left a c) (fun x hx => ?_) (refl _)
  exact Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp hx).1 (fun h => hc (h ▸ hx))

/-- Swapping a restricted name with a fresh name `c ∉ P.fn` preserves α-equivalence. -/
theorem res_swap_fresh {a c : Name} {P : Proc Name Const} (hc : c ∉ P.fn) :
    EquivAlpha (.res a P) (.res c (P.perm (Equiv.swap a c))) :=
  res_swap_fresh' (fun h => hc (Finset.mem_of_mem_erase h))

/-- Congruence of α-equivalence under iterated restriction. -/
theorem resList (cs : List Name) {P₁ P₂ : Proc Name Const} (h : EquivAlpha P₁ P₂) :
    EquivAlpha (Proc.resList cs P₁) (Proc.resList cs P₂) := by
  induction cs with
  | nil => rw [resList_nil, resList_nil]; exact h
  | cons _ _ ih =>
    rw [resList_cons, resList_cons]
    exact .res 1 rfl (fun _ _ => rfl) (by simpa using ih)

/-- Inversion lemma for `EquivAlpha` on `nil`. -/
@[simp] theorem nil_iff {P : Proc Name Const} : EquivAlpha .nil P ↔ P = .nil :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .nil⟩

/-- Inversion lemma for `EquivAlpha` on `inp`. -/
theorem inp_iff {a₁ a₂ : Name} {bs₁ bs₂ : List Name} {P₁ P₂ : Proc Name Const} :
    EquivAlpha (.inp a₁ bs₁ P₁) (.inp a₂ bs₂ P₂) ↔
      a₁ = a₂ ∧ BindAlpha EquivAlpha bs₁ P₁ bs₂ P₂ := by
  constructor
  · intro h; cases h with
    | inp π hmap hfix hbody => exact ⟨rfl, π, hmap, hfix, hbody⟩
  · rintro ⟨rfl, π, hmap, hfix, hbody⟩; exact .inp π hmap hfix hbody

/-- Inversion lemma for `EquivAlpha` on `bout`. -/
theorem bout_iff {a₁ a₂ : Name} {bs₁ bs₂ : List Name} {P₁ P₂ : Proc Name Const} :
    EquivAlpha (.bout a₁ bs₁ P₁) (.bout a₂ bs₂ P₂) ↔
      a₁ = a₂ ∧ BindAlpha EquivAlpha bs₁ P₁ bs₂ P₂ := by
  constructor
  · intro h; cases h with
    | bout π hmap hfix hbody => exact ⟨rfl, π, hmap, hfix, hbody⟩
  · rintro ⟨rfl, π, hmap, hfix, hbody⟩; exact .bout π hmap hfix hbody

/-- Inversion lemma for `EquivAlpha` on `rep`. -/
theorem rep_iff {a₁ a₂ : Name} {bs₁ bs₂ : List Name} {P₁ P₂ : Proc Name Const} :
    EquivAlpha (.rep a₁ bs₁ P₁) (.rep a₂ bs₂ P₂) ↔
      a₁ = a₂ ∧ BindAlpha EquivAlpha bs₁ P₁ bs₂ P₂ := by
  constructor
  · intro h; cases h with
    | rep π hmap hfix hbody => exact ⟨rfl, π, hmap, hfix, hbody⟩
  · rintro ⟨rfl, π, hmap, hfix, hbody⟩; exact .rep π hmap hfix hbody

/-- Inversion lemma for `EquivAlpha` on `res`. -/
theorem res_iff {a b : Name} {P₁ P₂ : Proc Name Const} :
    EquivAlpha (.res a P₁) (.res b P₂) ↔
      ∃ π : Equiv.Perm Name, π a = b ∧ (∀ x ∈ P₁.fn.erase a, π x = x) ∧
        EquivAlpha (P₁.perm π) P₂ := by
  constructor
  · intro h; cases h with
    | res π hmap hfix hbody => exact ⟨π, hmap, hfix, hbody⟩
  · rintro ⟨π, hmap, hfix, hbody⟩; exact .res π hmap hfix hbody

/-- Inversion lemma for `EquivAlpha` on `par`. -/
@[simp] theorem par_iff {P₁ P₂ Q₁ Q₂ : Proc Name Const} :
    EquivAlpha (.par P₁ Q₁) (.par P₂ Q₂) ↔ EquivAlpha P₁ P₂ ∧ EquivAlpha Q₁ Q₂ :=
  ⟨fun h => by cases h with | par hP hQ => exact ⟨hP, hQ⟩, fun ⟨hP, hQ⟩ => .par hP hQ⟩

/-- Inversion lemma for `EquivAlpha` on `conApp`. -/
@[simp] theorem conApp_iff {k₁ k₂ : Const} {args₁ args₂ : List Name} :
    EquivAlpha (.conApp k₁ args₁) (.conApp k₂ args₂) ↔ k₁ = k₂ ∧ args₁ = args₂ :=
  ⟨fun h => by cases h; exact ⟨rfl, rfl⟩, fun ⟨hk, ha⟩ => hk ▸ ha ▸ .conApp _ _⟩

/-- Fresh-name swap characterization of α-equivalence for restriction. -/
theorem res_iff_exists_fresh [Infinite Name] {a b : Name} {P₁ P₂ : Proc Name Const} :
    EquivAlpha (.res a P₁) (.res b P₂) ↔
      ∃ c : Name, c ∉ P₁.fn.erase a ∧ c ∉ P₂.fn.erase b ∧
        EquivAlpha (P₁.perm (Equiv.swap a c)) (P₂.perm (Equiv.swap b c)) := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (P₁.fn ∪ P₂.fn)
    have hc₁ : c ∉ P₁.fn := fun h₁ => hc (Finset.mem_union_left _ h₁)
    have hc₂ : c ∉ P₂.fn := fun h₂ => hc (Finset.mem_union_right _ h₂)
    obtain ⟨π, hπc, hπfix, hbody⟩ := res_iff.mp
      (((res_swap_fresh hc₁).symm.trans h).trans (res_swap_fresh hc₂))
    have hfix_all : ∀ x ∈ (P₁.perm (Equiv.swap a c)).fn, π x = x := by
      intro x hx
      by_cases hxc : x = c
      · exact hxc ▸ hπc
      · exact hπfix x (Finset.mem_erase.mpr ⟨hxc, hx⟩)
    exact ⟨c, fun hx => hc₁ (Finset.mem_of_mem_erase hx),
      fun hx => hc₂ (Finset.mem_of_mem_erase hx), (perm_of_eqOn_fn hfix_all).symm.trans hbody⟩
  · rintro ⟨c, hc₁, hc₂, hbody⟩
    have hstep : EquivAlpha (.res c (P₁.perm (Equiv.swap a c)))
        (.res c (P₂.perm (Equiv.swap b c))) :=
      .res 1 rfl (fun _ _ => rfl) (by simpa using hbody)
    exact (res_swap_fresh' hc₁).trans (hstep.trans (res_swap_fresh' hc₂).symm)

end Proc.EquivAlpha

/-! ### Abstraction α-Equivalence -/

/-- α-equivalence for list-abstracted processes `(xs) P ≡_α (ys) Q`. -/
def AbsEquivAlpha {Name : Type u} {Const : Type v} [DecidableEq Name]
    (xs : List Name) (P : Proc Name Const) (ys : List Name) (Q : Proc Name Const) : Prop :=
  BindAlpha Proc.EquivAlpha xs P ys Q

/-- Definitional expansion of `AbsEquivAlpha`. -/
lemma absEquivAlpha_def {Name : Type u} {Const : Type v} [DecidableEq Name]
    (xs : List Name) (P : Proc Name Const) (ys : List Name) (Q : Proc Name Const) :
    AbsEquivAlpha xs P ys Q = BindAlpha Proc.EquivAlpha xs P ys Q := by rfl

namespace AbsEquivAlpha

variable {Name : Type u} {Const : Type v} [DecidableEq Name]

/-- Unfolding lemma for `AbsEquivAlpha`. -/
theorem iff {xs ys : List Name} {P Q : Proc Name Const} :
    AbsEquivAlpha xs P ys Q ↔
      ∃ π : Equiv.Perm Name,
        xs.map π = ys ∧
        (∀ x ∈ P.fn \ xs.toFinset, π x = x) ∧
        Proc.EquivAlpha (P.perm π) Q :=
  Iff.rfl

/-- α-equivalent abstractions have the same parameter list length. -/
theorem length_eq {xs ys : List Name} {P Q : Proc Name Const}
    (h : AbsEquivAlpha xs P ys Q) : xs.length = ys.length := by
  rcases iff.mp h with ⟨π, hmap, _, _⟩
  rw [← hmap, List.length_map]

/-- α-equivalent abstractions have the same duplicate-freeness on parameter lists. -/
theorem nodup_iff {xs ys : List Name} {P Q : Proc Name Const}
    (h : AbsEquivAlpha xs P ys Q) : xs.Nodup ↔ ys.Nodup := by
  rcases iff.mp h with ⟨π, hmap, _, _⟩
  rw [← hmap, List.nodup_map_iff π.injective]

/-- α-equivalent abstractions have the same free names. -/
theorem fn_eq {xs ys : List Name} {P Q : Proc Name Const}
    (h : AbsEquivAlpha xs P ys Q) : P.fn \ xs.toFinset = Q.fn \ ys.toFinset := by
  rcases iff.mp h with ⟨π, hmap, hfix, hbody⟩
  rw [← hbody.fn_eq, Proc.fn_perm, ← hmap, list_toFinset_map, finset_sdiff_image_eq π _ _ hfix]

/-- α-equivalent abstractions have bodies of the same structural size. -/
theorem size_eq {xs ys : List Name} {P Q : Proc Name Const}
    (h : AbsEquivAlpha xs P ys Q) : P.size = Q.size := by
  rcases iff.mp h with ⟨π, _, _, hbody⟩
  rw [← hbody.size_eq, Proc.size_perm]

/-- Reflexivity of abstraction α-equivalence. -/
theorem refl (xs : List Name) (P : Proc Name Const) : AbsEquivAlpha xs P xs P :=
  iff.mpr ⟨1, by simp, fun _ _ => rfl, by simpa using Proc.EquivAlpha.refl P⟩

/-- Lifting process α-equivalence to identical parameter lists. -/
theorem of_equivAlpha (xs : List Name) {P Q : Proc Name Const} (h : Proc.EquivAlpha P Q) :
    AbsEquivAlpha xs P xs Q :=
  iff.mpr ⟨1, by simp, fun _ _ => rfl, by simpa using h⟩

/-- Renaming parameters via a permutation fixing free names yields an α-equivalent abstraction. -/
theorem of_perm_fresh {xs ys : List Name} {P : Proc Name Const} (π : Equiv.Perm Name)
    (hmap : xs.map π = ys) (hfix : ∀ x ∈ P.fn \ xs.toFinset, π x = x) :
    AbsEquivAlpha xs P ys (P.perm π) :=
  iff.mpr ⟨π, hmap, hfix, Proc.EquivAlpha.refl _⟩

/-- Symmetry of abstraction α-equivalence. -/
theorem symm {xs ys : List Name} {P Q : Proc Name Const}
    (h : AbsEquivAlpha xs P ys Q) : AbsEquivAlpha ys Q xs P := by
  have hfn := h.fn_eq
  rcases iff.mp h with ⟨π, hmap, hfix, hbody⟩
  refine iff.mpr ⟨π⁻¹, by rw [← hmap, List.map_map]; simp, fun x hx => ?_,
    by simpa using hbody.symm.perm π⁻¹⟩
  exact Equiv.Perm.inv_eq_iff_eq.mpr (hfix x (hfn ▸ hx)).symm

/-- Transitivity of abstraction α-equivalence. -/
theorem trans {xs ys zs : List Name} {P Q R : Proc Name Const}
    (h₁ : AbsEquivAlpha xs P ys Q) (h₂ : AbsEquivAlpha ys Q zs R) :
    AbsEquivAlpha xs P zs R := by
  have hfn := h₁.fn_eq
  rcases iff.mp h₁ with ⟨π₁, hmap₁, hfix₁, hbody₁⟩
  rcases iff.mp h₂ with ⟨π₂, hmap₂, hfix₂, hbody₂⟩
  refine iff.mpr ⟨π₂ * π₁, by rw [← hmap₂, ← hmap₁, List.map_map]; rfl, fun x hx => ?_, ?_⟩
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, hfix₁ x hx]
    exact hfix₂ x (hfn ▸ hx)
  · rw [← Proc.perm_mul]
    exact (hbody₁.perm π₂).trans hbody₂

/-- Abstraction α-equivalence is an equivalence relation on pairs `(xs, P)`. -/
theorem equivalence_prod :
    Equivalence (fun p q : List Name × Proc Name Const => AbsEquivAlpha p.1 p.2 q.1 q.2) :=
  ⟨fun p => refl p.1 p.2, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- Equivariance of abstraction α-equivalence. -/
theorem perm (σ : Equiv.Perm Name) {xs ys : List Name} {P Q : Proc Name Const}
    (h : AbsEquivAlpha xs P ys Q) :
    AbsEquivAlpha (xs.map σ) (P.perm σ) (ys.map σ) (Q.perm σ) := by
  rcases iff.mp h with ⟨π, hmap, hfix, hbody⟩
  refine iff.mpr ⟨σ * π * σ⁻¹, ?_, ?_, ?_⟩
  · rw [List.map_map]
    have hcomp : (⇑(σ * π * σ⁻¹) ∘ ⇑σ) = (⇑σ ∘ ⇑π) := by funext x; simp
    rw [hcomp, ← List.map_map, hmap]
  · intro y hy
    rw [Proc.fn_perm, list_toFinset_map, ← Finset.image_sdiff _ _ σ.injective] at hy
    exact conj_fix_image σ π hfix y hy
  · rw [Proc.perm_mul]
    have hmul : σ * π * σ⁻¹ * σ = σ * π := by simp [mul_assoc]
    rw [hmul, ← Proc.perm_mul]
    exact hbody.perm σ

/-- Equivalence form of equivariance for abstraction α-equivalence. -/
@[simp] theorem perm_iff (σ : Equiv.Perm Name) (xs ys : List Name) (P Q : Proc Name Const) :
    AbsEquivAlpha (xs.map σ) (P.perm σ) (ys.map σ) (Q.perm σ) ↔ AbsEquivAlpha xs P ys Q := by
  constructor
  · intro h
    have h' := h.perm σ⁻¹
    simpa [List.map_map, Function.comp_def] using h'
  · exact perm σ

/-- Fresh-binder witness characterization of abstraction α-equivalence. -/
theorem iff_exists_fresh [Infinite Name] {xs ys : List Name} {P Q : Proc Name Const} :
    AbsEquivAlpha xs P ys Q ↔
      ∃ (cs : List Name) (π₁ π₂ : Equiv.Perm Name),
        (∀ c ∈ cs, c ∉ P.fn ∧ c ∉ Q.fn) ∧
        xs.map π₁ = cs ∧ (∀ x ∈ P.fn \ xs.toFinset, π₁ x = x) ∧
        ys.map π₂ = cs ∧ (∀ x ∈ Q.fn \ ys.toFinset, π₂ x = x) ∧
        Proc.EquivAlpha (P.perm π₁) (Q.perm π₂) := by
  constructor
  · intro h
    have hfn := h.fn_eq
    rcases iff.mp h with ⟨π, hmap, hfix, hbody⟩
    have hdisj : ∀ y ∈ ys.dedup, y ∉ P.fn \ xs.toFinset := by
      intro y hy hyF
      rw [hfn, Finset.mem_sdiff] at hyF
      exact hyF.2 (List.mem_toFinset.mpr ((List.mem_dedup).mp hy))
    obtain ⟨σ, hσfix, hσfresh⟩ :=
      exists_perm_fix_finset_disjoint (P.fn \ xs.toFinset) (P.fn ∪ Q.fn)
        (List.nodup_dedup ys) hdisj
    refine ⟨ys.map σ, σ * π, σ, ?_, by rw [← hmap, List.map_map]; rfl, ?_, rfl,
      fun x hx => hσfix x (hfn ▸ hx), by rw [← Proc.perm_mul]; exact hbody.perm σ⟩
    · intro c hc
      rcases List.mem_map.mp hc with ⟨y, hy, rfl⟩
      have hnot := hσfresh y ((List.mem_dedup).mpr hy)
      exact ⟨fun hP => hnot (Finset.mem_union_left _ hP),
        fun hQ => hnot (Finset.mem_union_right _ hQ)⟩
    · intro x hx
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, hfix x hx, hσfix x hx]
  · rintro ⟨cs, π₁, π₂, _, hmap₁, hfix₁, hmap₂, hfix₂, hbody⟩
    exact (of_perm_fresh π₁ hmap₁ hfix₁).trans
      ((of_equivAlpha cs hbody).trans (of_perm_fresh π₂ hmap₂ hfix₂).symm)

end AbsEquivAlpha

end InternalPi

end
