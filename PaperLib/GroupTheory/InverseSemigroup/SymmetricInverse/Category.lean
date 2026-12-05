module

public import PaperLib.CategoryTheory.Monoidal.Presentation.Endomorphism
public import PaperLib.GroupTheory.InverseSemigroup.SymmetricInverse.Monoid

/-!
# The Symmetric Inverse Category $\mathcal{I}$

This module formalizes the symmetric inverse category $\mathcal{I}$
(`PaperLib.SymmetricInverseCat`) of partial bijections between finite sets $\mathrm{Fin}\,m$ and
$\mathrm{Fin}\,n$ as a strict $\mathbb{N}$-object tensor category (`StrictNatTensorCat`), relates
its endomorphism monoids to `PaperLib.SymmetricInverseMonoid n` via
`PaperLib.SymmetricInverseCat.endMonoidMulEquiv`, defines canonical generators and basic relations
in $\mathcal{I}$, and sets up the digraph $\Delta_{\mathcal{I}}$ and defining relation set
$\Xi_{\mathcal{I}}$ for East's tensor category presentation of $\mathcal{I}$.

## Main definitions

- `PaperLib.pequivTensor`: horizontal disjoint sum of partial bijections `Fin m₁ ≃. Fin n₁` and
  `Fin m₂ ≃. Fin n₂`, together with its `@[simp, grind =]` API.
- `PaperLib.SymmetricInverseCat`: the symmetric inverse category $\mathcal{I}$, equipped with
  `PaperLib.SymmetricInverseCat.instStrictNatTensorCat`, `DecidableEq`, `Inhabited`, `Nontrivial`,
  and canonical generators `PaperLib.SymmetricInverseCat.swapMor`,
  `PaperLib.SymmetricInverseCat.cupMor`, `PaperLib.SymmetricInverseCat.capMor`,
  `PaperLib.SymmetricInverseCat.lamMor`, `PaperLib.SymmetricInverseCat.rhoMor`.
- `PaperLib.SymmetricInverseCat.endMonoidMulEquiv`: monoid isomorphism between
  `PaperLib.CategoryTheory.NatCat.EndMonoid PaperLib.SymmetricInverseCat n` and
  `PaperLib.SymmetricInverseMonoid n`.
- `PaperLib.SymmInvTensorGen`, `PaperLib.symmInvTensorSrc`, `PaperLib.symmInvTensorTgt`,
  `PaperLib.symmInvTensorEval`, `PaperLib.symmInvTensorHom`, `PaperLib.SymmInvTensorRel`,
  `PaperLib.symmInvTensorRels`.

## Main results

- `PaperLib.pequivTensor_trans`: bifunctoriality of horizontal disjoint sum with respect to
  relational composition.
- `PaperLib.SymmetricInverseCat.swapMor_ne_idMor_two`: nontriviality witness $X \ne \iota_2$.
- `PaperLib.SymmetricInverseCat.swapMor_comp_swapMor`,
  `PaperLib.SymmetricInverseCat.braid_swapMor`,
  `PaperLib.SymmetricInverseCat.capMor_comp_cupMor`,
  `PaperLib.SymmetricInverseCat.swapMor_comp_cup_tensor_id`,
  `PaperLib.SymmetricInverseCat.cap_tensor_id_comp_swapMor`: soundness of the defining relations
  `(I1)`–`(I2)` in $\mathcal{I}$.
- `PaperLib.SymmetricInverseCat.lamMor_comp_rhoMor`: section-retraction identity
  $\lambda_n \circ \rho_n = \iota_n$.

## References

- J. East, *Presentations for tensor categories*, J. Comb. Algebra **7** (2023), 399–454,
  doi:10.4171/jca/82.
- A. Burroni, *Higher-dimensional word problems with applications to equational logic*, Theoret.
  Comput. Sci. **115** (1993), 43–62, doi:10.1016/0304-3975(93)90054-W.
- R. Street, *Low-dimensional topology and higher-order categories*, in *Proceedings of CT95*,
  Halifax, 1995.
- S. L. Lipscomb, *Symmetric Inverse Semigroups*, Math. Surveys Monogr. 46, AMS, 1996,
  doi:10.1090/surv/046.
- J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford Univ. Press, 1995,
  doi:10.1093/oso/9780198511946.001.0001.
-/

public section

namespace PaperLib

open _root_.PaperLib.CategoryTheory

/-! ### 1. Horizontal Tensor Product on `PEquiv` -/

section PEquivTensor

@[simp] private lemma fin_castAdd_eq_natAdd_iff {m n : ℕ} (i : Fin m) (j : Fin n) :
    Fin.castAdd n i = Fin.natAdd m j ↔ False :=
  ⟨fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega, False.elim⟩

@[simp] private lemma fin_natAdd_eq_castAdd_iff {m n : ℕ} (i : Fin m) (j : Fin n) :
    Fin.natAdd m j = Fin.castAdd n i ↔ False :=
  ⟨fun h ↦ (fin_castAdd_eq_natAdd_iff i j).mp h.symm, False.elim⟩

private lemma mem_finCongr_toPEquiv {m n : ℕ} (h : m = n) (x : Fin m) (y : Fin n) :
    y ∈ (finCongr h).toPEquiv x ↔ Fin.cast h x = y := by simp [Option.mem_def]

/-- Horizontal tensor (disjoint sum) of two partial bijections `f : Fin m₁ ≃. Fin n₁` and
`g : Fin m₂ ≃. Fin n₂` as a partial bijection `Fin (m₁ + m₂) ≃. Fin (n₁ + n₂)`. -/
@[expose] def pequivTensor {m₁ n₁ m₂ n₂ : ℕ} (f : Fin m₁ ≃. Fin n₁) (g : Fin m₂ ≃. Fin n₂) :
    Fin (m₁ + m₂) ≃. Fin (n₁ + n₂) where
  toFun x := match finSumFinEquiv.symm x with
    | .inl i => (f i).map (Fin.castAdd n₂)
    | .inr j => (g j).map (Fin.natAdd n₁)
  invFun y := match finSumFinEquiv.symm y with
    | .inl i => (f.symm i).map (Fin.castAdd m₂)
    | .inr j => (g.symm j).map (Fin.natAdd m₁)
  inv a b := by
    cases a using Fin.addCases <;> cases b using Fin.addCases <;>
      simp only [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        Option.map_eq_some_iff, Fin.castAdd_inj, Fin.natAdd_inj, exists_eq_right,
        f.eq_some_iff, g.eq_some_iff] <;>
      (simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
       constructor <;> rintro ⟨_, _, h⟩ <;> omega)

lemma pequivTensor_def {m₁ n₁ m₂ n₂ : ℕ} (f : Fin m₁ ≃. Fin n₁) (g : Fin m₂ ≃. Fin n₂)
    (x : Fin (m₁ + m₂)) :
    pequivTensor f g x = match finSumFinEquiv.symm x with
      | .inl i => (f i).map (Fin.castAdd n₂)
      | .inr j => (g j).map (Fin.natAdd n₁) := rfl

@[simp, grind =] theorem pequivTensor_castAdd {m₁ n₁ m₂ n₂ : ℕ} (f : Fin m₁ ≃. Fin n₁)
    (g : Fin m₂ ≃. Fin n₂) (i : Fin m₁) :
    pequivTensor f g (Fin.castAdd m₂ i) = (f i).map (Fin.castAdd n₂) := by
  simp [pequivTensor_def, finSumFinEquiv_symm_apply_castAdd]

@[simp, grind =] theorem pequivTensor_natAdd {m₁ n₁ m₂ n₂ : ℕ} (f : Fin m₁ ≃. Fin n₁)
    (g : Fin m₂ ≃. Fin n₂) (j : Fin m₂) :
    pequivTensor f g (Fin.natAdd m₁ j) = (g j).map (Fin.natAdd n₁) := by
  simp [pequivTensor_def, finSumFinEquiv_symm_apply_natAdd]

@[grind =] theorem mem_pequivTensor_castAdd_castAdd {m₁ n₁ m₂ n₂ : ℕ} (f : Fin m₁ ≃. Fin n₁)
    (g : Fin m₂ ≃. Fin n₂) (i : Fin m₁) (i' : Fin n₁) :
    Fin.castAdd n₂ i' ∈ pequivTensor f g (Fin.castAdd m₂ i) ↔ i' ∈ f i := by simp [Option.mem_def]

@[grind =] theorem mem_pequivTensor_natAdd_natAdd {m₁ n₁ m₂ n₂ : ℕ} (f : Fin m₁ ≃. Fin n₁)
    (g : Fin m₂ ≃. Fin n₂) (j : Fin m₂) (j' : Fin n₂) :
    Fin.natAdd n₁ j' ∈ pequivTensor f g (Fin.natAdd m₁ j) ↔ j' ∈ g j := by simp [Option.mem_def]

theorem not_mem_pequivTensor_castAdd_natAdd {m₁ n₁ m₂ n₂ : ℕ}
    (f : Fin m₁ ≃. Fin n₁) (g : Fin m₂ ≃. Fin n₂) (i : Fin m₁) (j' : Fin n₂) :
    Fin.natAdd n₁ j' ∉ pequivTensor f g (Fin.castAdd m₂ i) := by
  simp [Option.mem_def]

theorem not_mem_pequivTensor_natAdd_castAdd {m₁ n₁ m₂ n₂ : ℕ}
    (f : Fin m₁ ≃. Fin n₁) (g : Fin m₂ ≃. Fin n₂) (j : Fin m₂) (i' : Fin n₁) :
    Fin.castAdd n₂ i' ∉ pequivTensor f g (Fin.natAdd m₁ j) := by
  simp [Option.mem_def]

/-- Graph-membership characterization of `pequivTensor f g`. -/
@[grind =] theorem mem_pequivTensor_iff {m₁ n₁ m₂ n₂ : ℕ} (f : Fin m₁ ≃. Fin n₁)
    (g : Fin m₂ ≃. Fin n₂) {x : Fin (m₁ + m₂)} {y : Fin (n₁ + n₂)} :
    y ∈ pequivTensor f g x ↔
      (∃ (i : Fin m₁) (i' : Fin n₁), x = Fin.castAdd m₂ i ∧ y = Fin.castAdd n₂ i' ∧ i' ∈ f i) ∨
      (∃ (j : Fin m₂) (j' : Fin n₂), x = Fin.natAdd m₁ j ∧ y = Fin.natAdd n₁ j' ∧ j' ∈ g j) := by
  cases x using Fin.addCases <;> cases y using Fin.addCases <;> simp [Option.mem_def]

@[simp, grind =] theorem pequivTensor_symm {m₁ n₁ m₂ n₂ : ℕ} (f : Fin m₁ ≃. Fin n₁)
    (g : Fin m₂ ≃. Fin n₂) : (pequivTensor f g).symm = pequivTensor f.symm g.symm := by
  refine PEquiv.ext fun y ↦ Option.ext fun x ↦ ?_
  simp only [← Option.mem_def, PEquiv.mem_iff_mem]
  cases x using Fin.addCases <;> cases y using Fin.addCases <;>
    simp [f.eq_some_iff, g.eq_some_iff]

@[simp, grind =] theorem pequivTensor_refl (m n : ℕ) :
    pequivTensor (PEquiv.refl (Fin m)) (PEquiv.refl (Fin n)) = PEquiv.refl (Fin (m + n)) := by
  refine PEquiv.ext fun x ↦ ?_; cases x using Fin.addCases <;> simp

/-- Functoriality of `pequivTensor` with respect to relational composition `PEquiv.trans`. -/
theorem pequivTensor_trans {m₁ k₁ n₁ m₂ k₂ n₂ : ℕ} (f₁ : Fin m₁ ≃. Fin k₁)
    (f₂ : Fin k₁ ≃. Fin n₁) (g₁ : Fin m₂ ≃. Fin k₂) (g₂ : Fin k₂ ≃. Fin n₂) :
    (pequivTensor f₁ g₁).trans (pequivTensor f₂ g₂) =
      pequivTensor (f₁.trans f₂) (g₁.trans g₂) := by
  refine PEquiv.ext fun x ↦ Option.ext fun y ↦ ?_
  simp only [← Option.mem_def, PEquiv.mem_trans]
  cases x using Fin.addCases <;> cases y using Fin.addCases
  · simp only [mem_pequivTensor_castAdd_castAdd, PEquiv.mem_trans]
    refine ⟨fun ⟨z, h1, h2⟩ ↦ ?_, fun ⟨z, h1, h2⟩ ↦ ⟨Fin.castAdd k₂ z, by simpa, by simpa⟩⟩
    cases z using Fin.addCases with
    | left z => exact ⟨z, by simpa using h1, by simpa using h2⟩
    | right z => exact absurd h1 (not_mem_pequivTensor_castAdd_natAdd _ _ _ _)
  · simp only [not_mem_pequivTensor_castAdd_natAdd, iff_false, not_exists, not_and]
    intro z h1 h2; cases z using Fin.addCases <;> simp_all
  · simp only [not_mem_pequivTensor_natAdd_castAdd, iff_false, not_exists, not_and]
    intro z h1 h2; cases z using Fin.addCases <;> simp_all
  · simp only [mem_pequivTensor_natAdd_natAdd, PEquiv.mem_trans]
    refine ⟨fun ⟨z, h1, h2⟩ ↦ ?_, fun ⟨z, h1, h2⟩ ↦ ⟨Fin.natAdd k₁ z, by simpa, by simpa⟩⟩
    cases z using Fin.addCases with
    | left z => exact absurd h1 (not_mem_pequivTensor_natAdd_castAdd _ _ _ _)
    | right z => exact ⟨z, by simpa using h1, by simpa using h2⟩

end PEquivTensor

/-! ### 2. The Symmetric Inverse Category $\mathcal{I}$ (`SymmetricInverseCat`) -/

/-- The symmetric inverse category $\mathcal{I}$: morphisms are triples `(m, n, α)` where
`α : Fin m ≃. Fin n` is a partial bijection, composed left-to-right and tensored via
disjoint sum `pequivTensor`. -/
@[ext] structure SymmetricInverseCat : Type where
  /-- Source cardinality `m : ℕ` of the partial bijection. -/
  dom : ℕ
  /-- Target cardinality `n : ℕ` of the partial bijection. -/
  cod : ℕ
  /-- Underlying partial bijection `Fin dom ≃. Fin cod`. -/
  toPEquiv : Fin dom ≃. Fin cod

namespace SymmetricInverseCat
section Basic

/-- Extensionality for `SymmetricInverseCat` via domain/codomain equality and graph membership. -/
theorem ext_of_eq {a b : SymmetricInverseCat} (hd : a.dom = b.dom) (hc : a.cod = b.cod)
    (h : ∀ (x : Fin a.dom) (y : Fin a.cod),
      y ∈ a.toPEquiv x ↔ Fin.cast hc y ∈ b.toPEquiv (Fin.cast hd x)) : a = b := by
  rcases a with ⟨ad, ac, af⟩; rcases b with ⟨bd, bc, bf⟩
  dsimp at hd hc; subst hd hc; congr 1; exact PEquiv.ext fun x ↦ Option.ext fun y ↦ h x y

/-- Extensionality for morphisms of `SymmetricInverseCat` with identical `dom` and `cod`. -/
lemma mk_ext_mem_iff {m n : ℕ} {f g : Fin m ≃. Fin n}
    (h : ∀ (x : Fin m) (y : Fin n), y ∈ f x ↔ y ∈ g x) :
    (⟨m, n, f⟩ : SymmetricInverseCat) = ⟨m, n, g⟩ := ext_of_eq rfl rfl h

/-- Decidable equality on `SymmetricInverseCat`. -/
instance instDecidableEq : DecidableEq SymmetricInverseCat := fun a b ↦
  if hd : a.dom = b.dom then
    if hc : a.cod = b.cod then
      decidable_of_iff
        (∀ x : Fin a.dom, (a.toPEquiv x).map (Fin.cast hc) = b.toPEquiv (Fin.cast hd x))
        ⟨fun h ↦ ext_of_eq hd hc fun x y ↦ by
          have hx := congrArg (fun o ↦ Fin.cast hc y ∈ o) (h x)
          simpa only [Option.mem_def, Option.map_eq_some_iff, Fin.cast_inj, exists_eq_right]
            using hx.to_iff,
         fun hab x ↦ by
          rcases a with ⟨ad, ac, af⟩; rcases b with ⟨bd, bc, bf⟩
          dsimp at hd hc; subst hd hc; cases hab; simp⟩
    else isFalse fun h ↦ hc (congrArg cod h)
  else isFalse fun h ↦ hd (congrArg dom h)

/-- Default empty morphism `0 → 0` in `SymmetricInverseCat`. -/
instance instInhabited : Inhabited SymmetricInverseCat := ⟨⟨0, 0, PEquiv.refl (Fin 0)⟩⟩

@[simp] private lemma fin_cast_add_assoc_castAdd_castAdd (d e f : ℕ) (i : Fin d) :
    Fin.cast (Nat.add_assoc d e f) (Fin.castAdd f (Fin.castAdd e i)) = Fin.castAdd (e + f) i :=
  Fin.ext rfl

@[simp] private lemma fin_cast_add_assoc_castAdd_natAdd (d e f : ℕ) (i : Fin e) :
    Fin.cast (Nat.add_assoc d e f) (Fin.castAdd f (Fin.natAdd d i)) =
      Fin.natAdd d (Fin.castAdd f i) :=
  Fin.ext rfl

@[simp] private lemma fin_cast_add_assoc_natAdd (d e f : ℕ) (i : Fin f) :
    Fin.cast (Nat.add_assoc d e f) (Fin.natAdd (d + e) i) = Fin.natAdd d (Fin.natAdd e i) :=
  Fin.ext (Nat.add_assoc d e i)

/-- Strict `ℕ`-object tensor category instance on `SymmetricInverseCat`. -/
instance instStrictNatTensorCat : StrictNatTensorCat SymmetricInverseCat where
  dom := SymmetricInverseCat.dom
  cod := SymmetricInverseCat.cod
  idMor n := ⟨n, n, PEquiv.refl (Fin n)⟩
  comp a b h := ⟨a.dom, b.cod, a.toPEquiv.trans ((finCongr h).toPEquiv.trans b.toPEquiv)⟩
  dom_idMor _ := rfl; cod_idMor _ := rfl; dom_comp _ := rfl; cod_comp _ := rfl
  idMor_comp a := mk_ext_mem_iff fun _ _ ↦ by simp
  comp_idMor a := mk_ext_mem_iff fun _ _ ↦ by simp
  comp_assoc {a b c} hab hbc := mk_ext_mem_iff fun x y ↦ by
    simp only [PEquiv.mem_trans, mem_finCongr_toPEquiv, exists_eq_left']
    exact ⟨fun ⟨w, ⟨z, h1, h2⟩, h3⟩ ↦ ⟨z, h1, w, h2, h3⟩,
      fun ⟨z, h1, w, h2, h3⟩ ↦ ⟨w, ⟨z, h1, h2⟩, h3⟩⟩
  tensor a b := ⟨a.dom + b.dom, a.cod + b.cod, pequivTensor a.toPEquiv b.toPEquiv⟩
  tensor_assoc a b c := ext_of_eq (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _) fun x y ↦ by
    cases x using Fin.addCases with
    | left xab => cases xab using Fin.addCases <;> cases y using Fin.addCases with
      | left yab => cases yab using Fin.addCases <;> simp
      | right yc => simp
    | right xc => cases y using Fin.addCases with
      | left yab => cases yab using Fin.addCases <;> simp
      | right yc => simp
  idMor_zero_tensor a := ext_of_eq (Nat.zero_add _) (Nat.zero_add _) fun x y ↦ by
    cases x using Fin.addCases with
    | left x0 => exact x0.elim0
    | right xa => cases y using Fin.addCases with
      | left y0 => exact y0.elim0
      | right ya =>
        rw [show Fin.cast (Nat.zero_add a.dom) (Fin.natAdd 0 xa) = xa from Fin.ext (Nat.zero_add _),
          show Fin.cast (Nat.zero_add a.cod) (Fin.natAdd 0 ya) = ya from Fin.ext (Nat.zero_add _),
          mem_pequivTensor_natAdd_natAdd]
  tensor_idMor_zero a := ext_of_eq (Nat.add_zero _) (Nat.add_zero _) fun x y ↦ by
    cases x using Fin.addCases with
    | left xa => cases y using Fin.addCases with
      | left ya =>
        rw [show Fin.cast (Nat.add_zero a.dom) (Fin.castAdd 0 xa) = xa from Fin.ext rfl,
          show Fin.cast (Nat.add_zero a.cod) (Fin.castAdd 0 ya) = ya from Fin.ext rfl,
          mem_pequivTensor_castAdd_castAdd]
      | right y0 => exact y0.elim0
    | right x0 => exact x0.elim0
  dom_tensor _ _ := rfl; cod_tensor _ _ := rfl
  idMor_tensor_idMor m n := ext_of_eq rfl rfl fun _ _ ↦ by simp [pequivTensor_refl]
  tensor_comp {a b c d} hab hcd := by
    have hcongr : pequivTensor (finCongr hab).toPEquiv (finCongr hcd).toPEquiv =
        (finCongr (congrArg₂ (· + ·) hab hcd)).toPEquiv := PEquiv.ext fun x ↦ Option.ext fun y ↦ by
      simp only [← Option.mem_def]
      cases x using Fin.addCases <;> cases y using Fin.addCases <;>
        simp [Fin.ext_iff] <;> omega
    refine mk_ext_mem_iff fun x y ↦ ?_
    change y ∈ pequivTensor (a.toPEquiv.trans ((finCongr hab).toPEquiv.trans b.toPEquiv))
        (c.toPEquiv.trans ((finCongr hcd).toPEquiv.trans d.toPEquiv)) x ↔
      y ∈ (pequivTensor a.toPEquiv c.toPEquiv).trans
        ((finCongr (congrArg₂ (· + ·) hab hcd)).toPEquiv.trans
          (pequivTensor b.toPEquiv d.toPEquiv)) x
    rw [← pequivTensor_trans, ← pequivTensor_trans, hcongr]

/-- Extensionality via `NatCat.dom`, `NatCat.cod`, and graph membership. -/
theorem ext_of_natEq {a b : SymmetricInverseCat}
    (hd : NatCat.dom a = NatCat.dom b) (hc : NatCat.cod a = NatCat.cod b)
    (h : ∀ (x : Fin a.dom) (y : Fin a.cod),
      y ∈ a.toPEquiv x ↔ Fin.cast hc y ∈ b.toPEquiv (Fin.cast hd x)) : a = b :=
  ext_of_eq hd hc h

@[simp] lemma dom_mk (d c : ℕ) (f : Fin d ≃. Fin c) :
    NatCat.dom (⟨d, c, f⟩ : SymmetricInverseCat) = d := rfl

@[simp] lemma cod_mk (d c : ℕ) (f : Fin d ≃. Fin c) :
    NatCat.cod (⟨d, c, f⟩ : SymmetricInverseCat) = c := rfl

lemma idMor_eq_mk (n : ℕ) :
    (NatCat.idMor n : SymmetricInverseCat) = ⟨n, n, PEquiv.refl (Fin n)⟩ := rfl

@[simp, grind =] lemma toPEquiv_idMor (n : ℕ) :
    (NatCat.idMor n : SymmetricInverseCat).toPEquiv = PEquiv.refl (Fin n) := rfl

lemma comp_def (a b : SymmetricInverseCat) (h : NatCat.cod a = NatCat.dom b) :
    NatCat.comp a b h =
      ⟨a.dom, b.cod, a.toPEquiv.trans ((finCongr h).toPEquiv.trans b.toPEquiv)⟩ := rfl

@[simp, grind =] lemma toPEquiv_comp (a b : SymmetricInverseCat) (h : NatCat.cod a = NatCat.dom b) :
    (NatCat.comp a b h).toPEquiv =
      a.toPEquiv.trans ((finCongr h).toPEquiv.trans b.toPEquiv) := rfl

@[grind =] theorem mem_toPEquiv_comp_iff {a b : SymmetricInverseCat}
    (h : NatCat.cod a = NatCat.dom b) {x : Fin a.dom} {y : Fin b.cod} :
    y ∈ (NatCat.comp a b h).toPEquiv x ↔
      ∃ z : Fin a.cod, z ∈ a.toPEquiv x ∧ y ∈ b.toPEquiv (Fin.cast h z) := by
  rw [toPEquiv_comp]; simp only [PEquiv.mem_trans, mem_finCongr_toPEquiv, exists_eq_left']

@[simp] theorem comp_mk_mk {m k n : ℕ} (f : Fin m ≃. Fin k) (g : Fin k ≃. Fin n) :
    NatCat.comp (⟨m, k, f⟩ : SymmetricInverseCat) ⟨k, n, g⟩ rfl = ⟨m, n, f.trans g⟩ :=
  mk_ext_mem_iff fun _ _ ↦ by
    simp only [PEquiv.mem_trans, mem_finCongr_toPEquiv, Fin.cast_refl, id_eq, exists_eq_left']

lemma tensor_def (a b : SymmetricInverseCat) :
    StrictNatTensorCat.tensor a b =
      ⟨a.dom + b.dom, a.cod + b.cod, pequivTensor a.toPEquiv b.toPEquiv⟩ := rfl

@[simp, grind =] lemma toPEquiv_tensor (a b : SymmetricInverseCat) :
    (StrictNatTensorCat.tensor a b).toPEquiv = pequivTensor a.toPEquiv b.toPEquiv := rfl

@[simp] theorem tensor_mk_mk {m₁ n₁ m₂ n₂ : ℕ} (f : Fin m₁ ≃. Fin n₁) (g : Fin m₂ ≃. Fin n₂) :
    StrictNatTensorCat.tensor (⟨m₁, n₁, f⟩ : SymmetricInverseCat) ⟨m₂, n₂, g⟩ =
      ⟨m₁ + m₂, n₁ + n₂, pequivTensor f g⟩ := rfl

/-- Canonical monoid isomorphism between endomorphisms of `n` in `SymmetricInverseCat` and
`SymmetricInverseMonoid n`. -/
def endMonoidMulEquiv (n : ℕ) :
    NatCat.EndMonoid SymmetricInverseCat n ≃* SymmetricInverseMonoid n where
  toFun a := ⟨(finCongr a.2.1.symm).toPEquiv.trans (a.1.toPEquiv.trans (finCongr a.2.2).toPEquiv)⟩
  invFun α := ⟨⟨n, n, α.toPEquiv⟩, rfl, rfl⟩
  left_inv a := NatCat.EndMonoid.ext <| ext_of_eq a.2.1.symm a.2.2.symm fun x y ↦ by
    simp only [PEquiv.mem_trans, mem_finCongr_toPEquiv, exists_eq_left']
    exact ⟨fun ⟨w, hw, hy⟩ ↦ by subst hy; simpa [Fin.cast_cast] using hw,
      fun h ↦ ⟨Fin.cast a.2.2.symm y, h, by simp⟩⟩
  right_inv α := SymmetricInverseMonoid.ext_mem_iff fun x y ↦ by
    dsimp only; simp only [PEquiv.mem_trans, mem_finCongr_toPEquiv, Fin.cast_refl, id_eq]
    exact ⟨fun ⟨_, rfl, _, h, rfl⟩ ↦ h, fun h ↦ ⟨x, rfl, y, h, rfl⟩⟩
  map_mul' a b := SymmetricInverseMonoid.ext_mem_iff fun x y ↦ by
    dsimp only
    simp only [NatCat.EndMonoid.coe_mul, SymmetricInverseMonoid.mem_toPEquiv_mul_iff,
      toPEquiv_comp, PEquiv.mem_trans, mem_finCongr_toPEquiv, exists_eq_left']
    constructor
    · rintro ⟨w, ⟨z, hxz, hzw⟩, rfl⟩
      exact ⟨Fin.cast a.2.2 z, ⟨z, hxz, rfl⟩, w, by simpa [Fin.cast_cast] using hzw, rfl⟩
    · rintro ⟨z, ⟨w₁, hxw, rfl⟩, w₂, hzw, rfl⟩
      exact ⟨w₂, ⟨w₁, hxw, by simpa [Fin.cast_cast] using hzw⟩, rfl⟩

lemma endMonoidMulEquiv_def (n : ℕ) (a : NatCat.EndMonoid SymmetricInverseCat n) :
    endMonoidMulEquiv n a =
      ⟨(finCongr a.2.1.symm).toPEquiv.trans (a.1.toPEquiv.trans (finCongr a.2.2).toPEquiv)⟩ := by
  rfl

@[simp, grind =] lemma val_endMonoidMulEquiv_symm (n : ℕ) (α : SymmetricInverseMonoid n) :
    ((endMonoidMulEquiv n).symm α).1 = ⟨n, n, α.toPEquiv⟩ := by rfl

lemma toPEquiv_endMonoidMulEquiv_apply (n : ℕ) (α : SymmetricInverseMonoid n) :
    endMonoidMulEquiv n ⟨⟨n, n, α.toPEquiv⟩, rfl, rfl⟩ = α :=
  (endMonoidMulEquiv n).apply_symm_apply α

/-! ### 3. Canonical Generators, Basic Relations, and Non-Vacuity Witnesses -/

/-- The crossing morphism $X : 2 \to 2$ swapping `0` and `1` in `SymmetricInverseCat`. -/
@[expose] def swapMor : SymmetricInverseCat := ⟨2, 2, (Equiv.swap (0 : Fin 2) 1).toPEquiv⟩

lemma swapMor_def : swapMor = ⟨2, 2, (Equiv.swap (0 : Fin 2) 1).toPEquiv⟩ := rfl

@[simp, grind =] lemma dom_swapMor : NatCat.dom swapMor = 2 := rfl

@[simp, grind =] lemma cod_swapMor : NatCat.cod swapMor = 2 := rfl

@[simp, grind =] lemma toPEquiv_swapMor :
    swapMor.toPEquiv = (Equiv.swap (0 : Fin 2) 1).toPEquiv := rfl

/-- The deletion morphism $U : 1 \to 0$ (empty partial bijection) in `SymmetricInverseCat`. -/
@[expose] def cupMor : SymmetricInverseCat := ⟨1, 0, ⊥⟩

lemma cupMor_def : cupMor = ⟨1, 0, ⊥⟩ := rfl

@[simp, grind =] lemma dom_cupMor : NatCat.dom cupMor = 1 := rfl

@[simp, grind =] lemma cod_cupMor : NatCat.cod cupMor = 0 := rfl

@[simp, grind =] lemma toPEquiv_cupMor : cupMor.toPEquiv = ⊥ := rfl

/-- The insertion morphism $\cap : 0 \to 1$ (empty partial bijection) in `SymmetricInverseCat`. -/
@[expose] def capMor : SymmetricInverseCat := ⟨0, 1, ⊥⟩

lemma capMor_def : capMor = ⟨0, 1, ⊥⟩ := rfl

@[simp, grind =] lemma dom_capMor : NatCat.dom capMor = 0 := rfl

@[simp, grind =] lemma cod_capMor : NatCat.cod capMor = 1 := rfl

@[simp, grind =] lemma toPEquiv_capMor : capMor.toPEquiv = ⊥ := rfl

/-- The canonical section $\lambda_n = \iota_n \oplus \cap : n \to n + 1$ in
`SymmetricInverseCat`. -/
@[expose] def lamMor (n : ℕ) : SymmetricInverseCat :=
  StrictNatTensorCat.tensor (NatCat.idMor n) capMor

lemma lamMor_def (n : ℕ) : lamMor n = StrictNatTensorCat.tensor (NatCat.idMor n) capMor := rfl

@[simp, grind =] lemma dom_lamMor (n : ℕ) : NatCat.dom (lamMor n) = n := rfl

@[simp, grind =] lemma cod_lamMor (n : ℕ) : NatCat.cod (lamMor n) = n + 1 := rfl

/-- The canonical retraction $\rho_n = \iota_n \oplus U : n + 1 \to n$ in
`SymmetricInverseCat`. -/
@[expose] def rhoMor (n : ℕ) : SymmetricInverseCat :=
  StrictNatTensorCat.tensor (NatCat.idMor n) cupMor

lemma rhoMor_def (n : ℕ) : rhoMor n = StrictNatTensorCat.tensor (NatCat.idMor n) cupMor := rfl

@[simp, grind =] lemma dom_rhoMor (n : ℕ) : NatCat.dom (rhoMor n) = n + 1 := rfl

@[simp, grind =] lemma cod_rhoMor (n : ℕ) : NatCat.cod (rhoMor n) = n := rfl

/-- Non-tautology witness: the crossing morphism `swapMor` is distinct from `idMor 2`. -/
theorem swapMor_ne_idMor_two : swapMor ≠ NatCat.idMor 2 := fun h ↦ by
  have h0 := congrArg
    (fun a : SymmetricInverseCat ↦
      if h1 : 0 < a.dom then (a.toPEquiv ⟨0, h1⟩).map Fin.val else none) h
  change Option.map Fin.val (some (Equiv.swap (0 : Fin 2) 1 0)) =
    Option.map Fin.val (some (0 : Fin 2)) at h0
  simp at h0

/-- Nontriviality of `SymmetricInverseCat` (`swapMor ≠ idMor 2`). -/
instance instNontrivial : Nontrivial SymmetricInverseCat :=
  ⟨⟨swapMor, NatCat.idMor 2, swapMor_ne_idMor_two⟩⟩

/-- Involution relation $X \circ X = \iota_2$ in `SymmetricInverseCat`. -/
theorem swapMor_comp_swapMor : NatCat.comp swapMor swapMor (by simp) = NatCat.idMor 2 :=
  ext_of_natEq (by simp) (by simp) fun x y ↦ by
    rw [mem_toPEquiv_comp_iff]
    simp only [toPEquiv_swapMor, toPEquiv_idMor, Option.mem_def]
    fin_cases x <;> fin_cases y <;> decide

/-- Braid relation $(X \oplus \iota_1) \circ (\iota_1 \oplus X) \circ (X \oplus \iota_1) =
(\iota_1 \oplus X) \circ (X \oplus \iota_1) \circ (\iota_1 \oplus X)$ in `SymmetricInverseCat`. -/
theorem braid_swapMor :
    let XI := StrictNatTensorCat.tensor swapMor (NatCat.idMor 1)
    let IX := StrictNatTensorCat.tensor (NatCat.idMor 1) swapMor
    NatCat.comp (NatCat.comp XI IX (by simp [XI, IX])) XI (by simp [XI, IX]) =
      NatCat.comp (NatCat.comp IX XI (by simp [XI, IX])) IX (by simp [XI, IX]) :=
  ext_of_natEq (by simp) (by simp) fun x y ↦ by
    rw [mem_toPEquiv_comp_iff, mem_toPEquiv_comp_iff]
    simp only [toPEquiv_tensor, toPEquiv_swapMor, toPEquiv_idMor, Option.mem_def]
    fin_cases x <;> fin_cases y <;> decide

/-- Annihilation relation $\cap \circ U = \iota_0$ in `SymmetricInverseCat`. -/
theorem capMor_comp_cupMor : NatCat.comp capMor cupMor (by simp) = NatCat.idMor 0 :=
  ext_of_natEq (by simp) (by simp) fun x _ ↦ x.elim0

/-- Sliding relation $X \circ (U \oplus \iota_1) = \iota_1 \oplus U$ in `SymmetricInverseCat`. -/
theorem swapMor_comp_cup_tensor_id :
    NatCat.comp swapMor (StrictNatTensorCat.tensor cupMor (NatCat.idMor 1)) (by simp) =
      StrictNatTensorCat.tensor (NatCat.idMor 1) cupMor :=
  ext_of_natEq (by simp) (by simp) fun x y ↦ by
    rw [mem_toPEquiv_comp_iff]
    simp only [toPEquiv_swapMor, toPEquiv_tensor, toPEquiv_cupMor, toPEquiv_idMor, Option.mem_def]
    fin_cases x <;> fin_cases y <;> decide

/-- Sliding relation $(\cap \oplus \iota_1) \circ X = \iota_1 \oplus \cap$ in
`SymmetricInverseCat`. -/
theorem cap_tensor_id_comp_swapMor :
    NatCat.comp (StrictNatTensorCat.tensor capMor (NatCat.idMor 1)) swapMor (by simp) =
      StrictNatTensorCat.tensor (NatCat.idMor 1) capMor :=
  ext_of_natEq (by simp) (by simp) fun x y ↦ by
    rw [mem_toPEquiv_comp_iff]
    simp only [toPEquiv_tensor, toPEquiv_capMor, toPEquiv_idMor, toPEquiv_swapMor, Option.mem_def]
    fin_cases x; fin_cases y <;> decide

/-- Section-retraction identity $\lambda_n \circ \rho_n = \iota_n$ in `SymmetricInverseCat`. -/
theorem lamMor_comp_rhoMor (n : ℕ) :
    NatCat.comp (lamMor n) (rhoMor n) (by simp) = NatCat.idMor n := by
  have h1 : NatCat.comp (lamMor n) (rhoMor n) (by simp) =
      NatCat.comp (StrictNatTensorCat.tensor (NatCat.idMor n) capMor)
        (StrictNatTensorCat.tensor (NatCat.idMor n) cupMor) (by simp) :=
    NatCat.comp_congr (lamMor_def n) (rhoMor_def n) _ _
  have h2 : NatCat.comp (StrictNatTensorCat.tensor (NatCat.idMor n) capMor)
        (StrictNatTensorCat.tensor (NatCat.idMor n) cupMor) (by simp) =
      StrictNatTensorCat.tensor
        (NatCat.comp (NatCat.idMor n) (NatCat.idMor n)
          ((NatCat.cod_idMor n).trans (NatCat.dom_idMor n).symm))
        (NatCat.comp capMor cupMor (by simp)) :=
    (StrictNatTensorCat.tensor_comp _ _).symm
  have hid : NatCat.comp (NatCat.idMor n) (NatCat.idMor n)
        ((NatCat.cod_idMor n).trans (NatCat.dom_idMor n).symm) =
      (NatCat.idMor n : SymmetricInverseCat) :=
    (NatCat.comp_congr (congrArg NatCat.idMor (NatCat.dom_idMor (C := SymmetricInverseCat) n).symm)
      rfl _ _).trans (NatCat.idMor_comp (NatCat.idMor n))
  rw [h1, h2, hid, capMor_comp_cupMor, StrictNatTensorCat.tensor_idMor_zero]

end Basic
end SymmetricInverseCat

/-! ### 4. Digraph $\Delta_{\mathcal{I}}$ and Relations $\Xi_{\mathcal{I}}$ -/

/-- Generating edges of the symmetric inverse category digraph $\Delta_{\mathcal{I}}$:
`cross` ($X : 2 \to 2$), `cup` ($U : 1 \to 0$), and `cap` ($\cap : 0 \to 1$). -/
inductive SymmInvTensorGen : Type | cross | cup | cap
  deriving DecidableEq

/-- Source object map of the symmetric inverse category digraph $\Delta_{\mathcal{I}}$. -/
@[expose] def symmInvTensorSrc : SymmInvTensorGen → ℕ | .cross => 2 | .cup => 1 | .cap => 0

/-- Target object map of the symmetric inverse category digraph $\Delta_{\mathcal{I}}$. -/
@[expose] def symmInvTensorTgt : SymmInvTensorGen → ℕ | .cross => 2 | .cup => 0 | .cap => 1

@[simp, grind =] lemma symmInvTensorSrc_cross : symmInvTensorSrc .cross = 2 := rfl

@[simp, grind =] lemma symmInvTensorSrc_cup : symmInvTensorSrc .cup = 1 := rfl

@[simp, grind =] lemma symmInvTensorSrc_cap : symmInvTensorSrc .cap = 0 := rfl

@[simp, grind =] lemma symmInvTensorTgt_cross : symmInvTensorTgt .cross = 2 := rfl

@[simp, grind =] lemma symmInvTensorTgt_cup : symmInvTensorTgt .cup = 0 := rfl

@[simp, grind =] lemma symmInvTensorTgt_cap : symmInvTensorTgt .cap = 1 := rfl

/-- Evaluation of $\Delta_{\mathcal{I}}$ generators in `SymmetricInverseCat`. -/
@[expose] def symmInvTensorEval : SymmInvTensorGen → SymmetricInverseCat
  | .cross => SymmetricInverseCat.swapMor
  | .cup => SymmetricInverseCat.cupMor
  | .cap => SymmetricInverseCat.capMor

lemma symmInvTensorEval_def (e : SymmInvTensorGen) :
    symmInvTensorEval e = match e with
      | .cross => SymmetricInverseCat.swapMor
      | .cup => SymmetricInverseCat.cupMor
      | .cap => SymmetricInverseCat.capMor := by cases e <;> rfl

@[simp, grind =] lemma symmInvTensorEval_cross :
    symmInvTensorEval .cross = SymmetricInverseCat.swapMor := rfl

@[simp, grind =] lemma symmInvTensorEval_cup :
    symmInvTensorEval .cup = SymmetricInverseCat.cupMor := rfl

@[simp, grind =] lemma symmInvTensorEval_cap :
    symmInvTensorEval .cap = SymmetricInverseCat.capMor := rfl

/-- Canonical strict tensor functor from the free strict tensor category over $\Delta_{\mathcal{I}}$
to `SymmetricInverseCat`. -/
noncomputable def symmInvTensorHom :
    StrictNatTensorHom (FreeStrictTensorCat symmInvTensorSrc symmInvTensorTgt)
      SymmetricInverseCat :=
  FreeStrictTensorCat.lift symmInvTensorEval
    (fun | .cross | .cup | .cap => rfl) (fun | .cross | .cup | .cap => rfl)

lemma symmInvTensorHom_def :
    symmInvTensorHom = FreeStrictTensorCat.lift symmInvTensorEval
      (fun | .cross | .cup | .cap => rfl) (fun | .cross | .cup | .cap => rfl) := by rfl

@[simp, grind =] lemma symmInvTensorHom_of (e : SymmInvTensorGen) :
    symmInvTensorHom (FreeStrictTensorCat.of e) = symmInvTensorEval e := by rfl

/-- Defining relations `(I1)` and `(I2)` for East's tensor presentation of $\mathcal{I}$. -/
inductive SymmInvTensorRel :
    FreeStrictTensorCat symmInvTensorSrc symmInvTensorTgt →
    FreeStrictTensorCat symmInvTensorSrc symmInvTensorTgt → Prop
  | involution : SymmInvTensorRel
      (NatCat.comp (FreeStrictTensorCat.of .cross) (FreeStrictTensorCat.of .cross)
        (by simp)) (NatCat.idMor 2)
  | braid : SymmInvTensorRel
      (NatCat.comp (NatCat.comp
        (StrictNatTensorCat.tensor (FreeStrictTensorCat.of .cross) (NatCat.idMor 1))
        (StrictNatTensorCat.tensor (NatCat.idMor 1) (FreeStrictTensorCat.of .cross))
        (by simp))
        (StrictNatTensorCat.tensor (FreeStrictTensorCat.of .cross) (NatCat.idMor 1))
        (by simp))
      (NatCat.comp (NatCat.comp
        (StrictNatTensorCat.tensor (NatCat.idMor 1) (FreeStrictTensorCat.of .cross))
        (StrictNatTensorCat.tensor (FreeStrictTensorCat.of .cross) (NatCat.idMor 1))
        (by simp))
        (StrictNatTensorCat.tensor (NatCat.idMor 1) (FreeStrictTensorCat.of .cross))
        (by simp))
  | cap_cup : SymmInvTensorRel
      (NatCat.comp (FreeStrictTensorCat.of .cap) (FreeStrictTensorCat.of .cup)
        (by simp)) (NatCat.idMor 0)
  | cross_cup : SymmInvTensorRel
      (NatCat.comp (FreeStrictTensorCat.of .cross)
        (StrictNatTensorCat.tensor (FreeStrictTensorCat.of .cup) (NatCat.idMor 1))
        (by simp))
      (StrictNatTensorCat.tensor (NatCat.idMor 1) (FreeStrictTensorCat.of .cup))
  | cap_cross : SymmInvTensorRel
      (NatCat.comp (StrictNatTensorCat.tensor (FreeStrictTensorCat.of .cap) (NatCat.idMor 1))
        (FreeStrictTensorCat.of .cross) (by simp))
      (StrictNatTensorCat.tensor (NatCat.idMor 1) (FreeStrictTensorCat.of .cap))

/-- Set of defining tensor relations $\Xi_{\mathcal{I}}$ for `SymmetricInverseCat`. -/
@[expose] def symmInvTensorRels :
    Set (FreeStrictTensorCat symmInvTensorSrc symmInvTensorTgt ×
      FreeStrictTensorCat symmInvTensorSrc symmInvTensorTgt) :=
  { p | SymmInvTensorRel p.1 p.2 }

lemma symmInvTensorRels_def : symmInvTensorRels = { p | SymmInvTensorRel p.1 p.2 } := rfl

@[simp, grind =] lemma mem_symmInvTensorRels_iff {u v :
    FreeStrictTensorCat symmInvTensorSrc symmInvTensorTgt} :
    (u, v) ∈ symmInvTensorRels ↔ SymmInvTensorRel u v := Iff.rfl

end PaperLib
