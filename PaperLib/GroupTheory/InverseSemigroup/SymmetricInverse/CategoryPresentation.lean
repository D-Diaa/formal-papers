module

public import PaperLib.GroupTheory.InverseSemigroup.SymmetricInverse.Category

/-!
# East's Tensor Category Presentation of $\mathcal{I}$

This module proves East's 3-generator, 5-relation strict tensor category presentation
$\mathrm{TCat}\langle \Delta_{\mathcal{I}} : \Xi_{\mathcal{I}} \rangle$ of the symmetric inverse
category $\mathcal{I}$ (`PaperLib.SymmetricInverseCat.hasTensorCatPresentation`), deduces the
canonical strict tensor isomorphism `PaperLib.SymmetricInverseCat.presentedEquiv`, and exposes
reusable congruence rewriting lemmas for whiskered generators under
`PaperLib.CategoryTheory.tensorConGen PaperLib.symmInvTensorRels`.

## Main definitions

- `PaperLib.SymmetricInverseCat.presentedEquiv`: canonical strict tensor equivalence
  $\mathrm{TCat}\langle \Delta_{\mathcal{I}} : \Xi_{\mathcal{I}} \rangle \simeq \mathcal{I}$.

## Main results

- `PaperLib.SymmetricInverseCat.tensorConGen_cup_tensor_idMor`,
  `PaperLib.SymmetricInverseCat.tensorConGen_cap_tensor_idMor`,
  `PaperLib.SymmetricInverseCat.tensorConGen_whiskerTensorEdge_cup_succ`,
  `PaperLib.SymmetricInverseCat.tensorConGen_whiskerTensorEdge_cap_succ`: sliding rules for
  whiskered `cup` and `cap` edges modulo `tensorConGen symmInvTensorRels`.
- `PaperLib.SymmetricInverseCat.hasTensorCatPresentation`: East's tensor presentation theorem for
  $\mathcal{I}$.
- `PaperLib.SymmetricInverseCat.surjective_symmInvTensorHom`,
  `PaperLib.SymmetricInverseCat.symmInvTensorHom_eq_iff`,
  `PaperLib.SymmetricInverseCat.not_tensorConGen_cross_idMor`.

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

namespace SymmetricInverseCat
section TensorPresentation

private abbrev FreeTensorI := FreeStrictTensorCat symmInvTensorSrc symmInvTensorTgt

private noncomputable abbrev ι (n : ℕ) : FreeTensorI := NatCat.idMor n

private noncomputable abbrev tns (a b : FreeTensorI) : FreeTensorI := StrictNatTensorCat.tensor a b

private theorem mkCompEq {C : Type*} [NatCat C] {a b : C}
    (h : NatCat.cod a = NatCat.dom b) : NatCat.cod a = NatCat.dom b := h

private def castSuccPEquiv (n : ℕ) : Fin n ≃. Fin (n + 1) where
  toFun i := some (Fin.castSucc i)
  invFun k := if h : (k : ℕ) < n then some ⟨k, h⟩ else none
  inv a b := by
    constructor
    · split_ifs with h
      · intro hb; exact congrArg some (Fin.ext (congrArg Fin.val (Option.some.inj hb)).symm)
      · intro hb; cases hb
    · intro h; have hb : Fin.castSucc a = b := Option.some.inj h; subst hb
      split_ifs with hlt <;> [rfl; exact absurd a.2 hlt]

private lemma mem_castSuccPEquiv_iff {n : ℕ} {i : Fin n} {k : Fin (n + 1)} :
    k ∈ castSuccPEquiv n i ↔ Fin.castSucc i = k := by
  simp [castSuccPEquiv, Option.mem_def, eq_comm]

private lemma mem_castSuccPEquiv_symm_iff {n : ℕ} {k : Fin (n + 1)} {i : Fin n} :
    i ∈ (castSuccPEquiv n).symm k ↔ Fin.castSucc i = k := by
  rw [PEquiv.mem_iff_mem, mem_castSuccPEquiv_iff]

private lemma lamMor_eq_mk (n : ℕ) : lamMor n = ⟨n, n + 1, castSuccPEquiv n⟩ := by
  rw [lamMor_def, idMor_eq_mk, capMor_def, tensor_mk_mk]
  refine mk_ext_mem_iff fun x y ↦ ?_
  rw [mem_castSuccPEquiv_iff]
  cases x using Fin.addCases with
  | left x' => cases y using Fin.addCases with
    | left i =>
      rw [mem_pequivTensor_castAdd_castAdd]
      simp only [PEquiv.refl_apply, Option.mem_def, Option.some.injEq, Fin.ext_iff,
        Fin.val_castSucc, Fin.val_castAdd]
    | right j =>
      rw [Fin.eq_zero j]
      have hlt := x'.isLt
      simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_castAdd, Fin.val_natAdd, Nat.add_zero]
      exact ⟨fun h ↦ absurd h (not_mem_pequivTensor_castAdd_natAdd _ _ _ _), fun h ↦ by omega⟩
  | right x0 => exact x0.elim0

private lemma rhoMor_eq_mk (n : ℕ) : rhoMor n = ⟨n + 1, n, (castSuccPEquiv n).symm⟩ := by
  rw [rhoMor_def, idMor_eq_mk, cupMor_def, tensor_mk_mk]
  refine mk_ext_mem_iff fun x y ↦ ?_
  rw [mem_castSuccPEquiv_symm_iff]
  cases y using Fin.addCases with
  | left y' => cases x using Fin.addCases with
    | left i =>
      rw [mem_pequivTensor_castAdd_castAdd]
      simp only [PEquiv.refl_apply, Option.mem_def, Option.some.injEq, Fin.ext_iff,
        Fin.val_castSucc, Fin.val_castAdd, eq_comm]
    | right j =>
      rw [Fin.eq_zero j]
      have hlt := y'.isLt
      simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_castAdd, Fin.val_natAdd, Nat.add_zero]
      exact ⟨fun h ↦ absurd h (not_mem_pequivTensor_natAdd_castAdd _ _ _ _), fun h ↦ by omega⟩
  | right y0 => exact y0.elim0

private noncomputable def liftCastSucc {n : ℕ} :
    SymmetricInverseMonoid n →* SymmetricInverseMonoid (n + 1) where
  toFun α := ⟨pequivTensor α.toPEquiv (PEquiv.refl (Fin 1))⟩
  map_one' := SymmetricInverseMonoid.ext (pequivTensor_refl n 1)
  map_mul' α β := SymmetricInverseMonoid.ext <| by
    change pequivTensor (α * β).toPEquiv (PEquiv.refl (Fin 1)) =
      (pequivTensor α.toPEquiv (PEquiv.refl (Fin 1))).trans
        (pequivTensor β.toPEquiv (PEquiv.refl (Fin 1)))
    rw [SymmetricInverseMonoid.toPEquiv_mul, pequivTensor_trans, PEquiv.refl_trans]

private lemma mem_toPEquiv_liftCastSucc_iff {n : ℕ} (α : SymmetricInverseMonoid n)
    {x y : Fin (n + 1)} :
    y ∈ (liftCastSucc α).toPEquiv x ↔
      (∃ (i j : Fin n), x = Fin.castSucc i ∧ y = Fin.castSucc j ∧ j ∈ α.toPEquiv i) ∨
      (x = Fin.last n ∧ y = Fin.last n) := by
  dsimp only [liftCastSucc, MonoidHom.coe_mk, OneHom.coe_mk]; rw [mem_pequivTensor_iff]
  constructor
  · rintro (⟨i, j, rfl, rfl, hij⟩ | ⟨a, b, rfl, rfl, _⟩)
    · exact .inl ⟨i, j, rfl, rfl, hij⟩
    · rw [Fin.eq_zero a, Fin.eq_zero b]; exact .inr ⟨rfl, rfl⟩
  · rintro (⟨i, j, rfl, rfl, hij⟩ | ⟨rfl, rfl⟩)
    · exact .inl ⟨i, j, rfl, rfl, hij⟩
    · exact .inr ⟨0, 0, rfl, rfl, rfl⟩

private def shiftGen (n : ℕ) : SymmInvGen n → FreeMonoid (SymmInvGen (n + 1))
  | .inl i => .of (.inl (Fin.castLE (by omega) i))
  | .inr j => .of (.inr (Fin.castSucc j))

private lemma eval_shiftGen (n : ℕ) (g : SymmInvGen n) :
    FreeMonoid.lift (symmInvEval (n + 1)) (shiftGen n g) = liftCastSucc (symmInvEval n g) := by
  rcases g with i | j <;> refine SymmetricInverseMonoid.ext_mem_iff fun x y ↦ ?_
  · have hi : i.1 + 1 < n := by omega
    simp only [shiftGen, FreeMonoid.lift_eval_of, symmInvEval_inl,
      SymmetricInverseMonoid.mem_toPEquiv_sGen_iff, mem_toPEquiv_liftCastSucc_iff]
    cases x using Fin.lastCases <;> cases y using Fin.lastCases
    · simp [Fin.ext_iff, TauCeti.BraidGroup.val_transposition_apply]; split_ifs <;> omega
    · simp only [Fin.ext_iff, TauCeti.BraidGroup.val_transposition_apply, Fin.val_last,
        Fin.val_castLE, Fin.val_castSucc]
      refine ⟨fun h ↦ by split_ifs at h <;> omega, ?_⟩
      rintro (⟨_, _, _h, _⟩ | ⟨_h, _⟩) <;> omega
    · simp only [Fin.ext_iff, TauCeti.BraidGroup.val_transposition_apply, Fin.val_castSucc,
        Fin.val_castLE, Fin.val_last]
      refine ⟨fun h ↦ by split_ifs at h <;> omega, ?_⟩
      rintro (⟨_, _, _, _h, _⟩ | ⟨_, _h⟩) <;> omega
    · rename_i x₀ y₀
      simp only [Fin.castSucc_inj, Fin.castSucc_ne_last, false_and, or_false]
      constructor
      · intro h; refine ⟨x₀, y₀, rfl, rfl, ?_⟩
        simp only [Fin.ext_iff, TauCeti.BraidGroup.val_transposition_apply, Fin.val_castSucc,
          Fin.val_castLE] at h ⊢
        split_ifs at h ⊢ <;> omega
      · rintro ⟨a, b, rfl, rfl, hab⟩
        simp only [Fin.ext_iff, TauCeti.BraidGroup.val_transposition_apply, Fin.val_castSucc,
          Fin.val_castLE] at hab ⊢
        split_ifs at hab ⊢ <;> omega
  · simp only [shiftGen, FreeMonoid.lift_eval_of, symmInvEval_inr,
      SymmetricInverseMonoid.mem_toPEquiv_eGen_iff, mem_toPEquiv_liftCastSucc_iff]
    cases x using Fin.lastCases <;> cases y using Fin.lastCases
    · exact ⟨fun _ ↦ .inr ⟨rfl, rfl⟩, fun _ ↦ ⟨(Fin.castSucc_ne_last j).symm, rfl⟩⟩
    · refine ⟨fun ⟨_, h⟩ ↦ (Fin.castSucc_ne_last _ h.symm).elim, ?_⟩
      rintro (⟨_, _, h, _⟩ | ⟨_, h⟩)
      · exact (Fin.castSucc_ne_last _ h.symm).elim
      · exact (Fin.castSucc_ne_last _ h).elim
    · refine ⟨fun ⟨_, h⟩ ↦ (Fin.castSucc_ne_last _ h).elim, ?_⟩
      rintro (⟨_, _, _, h, _⟩ | ⟨h, _⟩)
      · exact (Fin.castSucc_ne_last _ h.symm).elim
      · exact (Fin.castSucc_ne_last _ h).elim
    · rename_i x₀ y₀
      refine ⟨fun ⟨hne, heq⟩ ↦ .inl ⟨x₀, y₀, rfl, rfl,
          fun h ↦ hne (congrArg Fin.castSucc h), Fin.castSucc_injective _ heq⟩, ?_⟩
      rintro (⟨a, b, ha, hb, hne, heq⟩ | ⟨h, _⟩)
      · obtain rfl := Fin.castSucc_injective _ ha; obtain rfl := Fin.castSucc_injective _ hb
        exact ⟨fun h ↦ hne (Fin.castSucc_injective _ h), congrArg Fin.castSucc heq⟩
      · exact (Fin.castSucc_ne_last _ h).elim

private lemma eval_lift_shiftGen (n : ℕ) (v : FreeMonoid (SymmInvGen n)) :
    FreeMonoid.lift (symmInvEval (n + 1)) (FreeMonoid.lift (shiftGen n) v) =
      liftCastSucc (FreeMonoid.lift (symmInvEval n) v) := by
  change ((FreeMonoid.lift (symmInvEval (n + 1))).comp (FreeMonoid.lift (shiftGen n))) v =
    (liftCastSucc.comp (FreeMonoid.lift (symmInvEval n))) v
  congr 1; exact FreeMonoid.hom_eq fun g ↦ by simp [eval_shiftGen]

private def restrictCastSucc {n : ℕ} (α : SymmetricInverseMonoid (n + 1)) :
    SymmetricInverseMonoid n :=
  ⟨(castSuccPEquiv n).trans (α.toPEquiv.trans (castSuccPEquiv n).symm)⟩

private lemma mem_toPEquiv_restrictCastSucc_iff {n : ℕ} (α : SymmetricInverseMonoid (n + 1))
    {i j : Fin n} :
    j ∈ (restrictCastSucc α).toPEquiv i ↔ Fin.castSucc j ∈ α.toPEquiv (Fin.castSucc i) := by
  simp only [restrictCastSucc, PEquiv.mem_trans, mem_castSuccPEquiv_iff,
    mem_castSuccPEquiv_symm_iff]
  exact ⟨fun ⟨_, rfl, _, h, rfl⟩ ↦ h, fun h ↦ ⟨Fin.castSucc i, rfl, Fin.castSucc j, h, rfl⟩⟩

private lemma eLast_mul_restrict_eq {n : ℕ} (β : SymmetricInverseMonoid (n + 1)) :
    SymmetricInverseMonoid.eGen (Fin.last n) *
      liftCastSucc (restrictCastSucc (SymmetricInverseMonoid.eGen (Fin.last n) * β *
        SymmetricInverseMonoid.eGen (Fin.last n))) *
      SymmetricInverseMonoid.eGen (Fin.last n) =
    SymmetricInverseMonoid.eGen (Fin.last n) * β * SymmetricInverseMonoid.eGen (Fin.last n) := by
  refine SymmetricInverseMonoid.ext_mem_iff fun x y ↦ ?_
  simp only [SymmetricInverseMonoid.mem_toPEquiv_mul_iff,
    SymmetricInverseMonoid.mem_toPEquiv_eGen_iff, mem_toPEquiv_liftCastSucc_iff]
  constructor
  · rintro ⟨_, ⟨_, ⟨hxn, rfl⟩, hzu⟩, ⟨hyn, rfl⟩⟩
    rcases hzu with ⟨i, j, hi, rfl, hij⟩ | ⟨hxl, _⟩
    · rw [mem_toPEquiv_restrictCastSucc_iff] at hij
      simp only [SymmetricInverseMonoid.mem_toPEquiv_mul_iff,
        SymmetricInverseMonoid.mem_toPEquiv_eGen_iff] at hij
      rcases hij with ⟨_, ⟨_, ⟨_, rfl⟩, hβ⟩, ⟨_, rfl⟩⟩; rw [← hi] at hβ
      exact ⟨Fin.castSucc j, ⟨x, ⟨hxn, rfl⟩, hβ⟩, ⟨hyn, rfl⟩⟩
    · exact absurd hxl hxn
  · rintro ⟨_, ⟨_, ⟨hxn, rfl⟩, hxy⟩, ⟨hyn, rfl⟩⟩
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hxn
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hyn
    refine ⟨Fin.castSucc j, ⟨Fin.castSucc i, ⟨hxn, rfl⟩, .inl ⟨i, j, rfl, rfl, ?_⟩⟩, ⟨hyn, rfl⟩⟩
    rw [mem_toPEquiv_restrictCastSucc_iff]
    simp only [SymmetricInverseMonoid.mem_toPEquiv_mul_iff,
      SymmetricInverseMonoid.mem_toPEquiv_eGen_iff]
    exact ⟨Fin.castSucc j, ⟨Fin.castSucc i, ⟨hxn, rfl⟩, hxy⟩, ⟨hyn, rfl⟩⟩

private noncomputable def eCupCap : FreeTensorI :=
  NatCat.comp (.of .cup) (.of .cap) (mkCompEq rfl)

@[simp] private lemma dom_eCupCap : NatCat.dom eCupCap = 1 := (NatCat.dom_comp _).trans rfl

@[simp] private lemma cod_eCupCap : NatCat.cod eCupCap = 1 := (NatCat.cod_comp _).trans rfl

private lemma symmInvTensorHom_eCupCap : symmInvTensorHom eCupCap = ⟨1, 1, ⊥⟩ := by
  have h : symmInvTensorHom eCupCap = NatCat.comp cupMor capMor (mkCompEq rfl) :=
    (symmInvTensorHom.map_comp _).trans
      (NatCat.comp_congr (symmInvTensorHom_of .cup) (symmInvTensorHom_of .cap) _ (mkCompEq rfl))
  rw [h]
  refine ext_of_natEq rfl rfl fun x y ↦ ?_
  rw [mem_toPEquiv_comp_iff]; exact ⟨fun ⟨z, _⟩ ↦ z.elim0, fun hy ↦ by simp at hy⟩

private noncomputable def hatSGen (n : ℕ) (i : Fin (n - 1)) : FreeTensorI :=
  tns (tns (ι i.1) (.of .cross)) (ι (n - 2 - i.1))

private noncomputable def hatEGen (n : ℕ) (j : Fin n) : FreeTensorI :=
  tns (tns (ι j.1) eCupCap) (ι (n - 1 - j.1))

private noncomputable def hatEdge : EndoEdge SymmInvGen → FreeTensorI
  | .inl (n, true) => tns (ι n) (.of .cap)
  | .inl (n, false) => tns (ι n) (.of .cup)
  | .inr ⟨n, .inl i⟩ => hatSGen n i
  | .inr ⟨n, .inr j⟩ => hatEGen n j

private noncomputable def endPhi (n : ℕ) :
    FreeMonoid (SymmInvGen n) →* NatCat.EndMonoid SymmetricInverseCat n :=
  (endMonoidMulEquiv n).symm.toMonoidHom.comp
    ((SymmetricInverseMonoid.presentedMulEquiv n).toMonoidHom.comp
      (PresentedMonoid.mk (symmInvRels n)))

private lemma endPhi_eq_lift (n : ℕ) :
    endPhi n = (endMonoidMulEquiv n).symm.toMonoidHom.comp (FreeMonoid.lift (symmInvEval n)) :=
  FreeMonoid.hom_eq fun g ↦ by
    simp only [endPhi, MonoidHom.coe_comp, Function.comp_apply, FreeMonoid.lift_eval_of]
    exact congrArg _ (SymmetricInverseMonoid.presentedMulEquiv_of n g)

private lemma hA3_symmInv (n : ℕ) :
    HasMonoidPresentation { p | symmInvRels n p.1 p.2 } (endPhi n) := by
  refine ⟨(endMonoidMulEquiv n).symm.surjective.comp
      ((SymmetricInverseMonoid.presentedMulEquiv n).surjective.comp
        PresentedMonoid.surjective_mk), fun u v ↦ ?_⟩
  change _ ↔ (u, v) ∈ conGen (symmInvRels n); rw [endPhi_eq_lift]
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
    (endMonoidMulEquiv n).symm.injective.eq_iff]
  exact SymmetricInverseMonoid.lift_symmInvEval_eq_iff n u v

private lemma hA10_symmInv (x : EndoEdge SymmInvGen) :
    symmInvTensorHom (hatEdge x) =
      endoLift lamMor rhoMor dom_lamMor cod_lamMor dom_rhoMor cod_rhoMor endPhi
        (FreeNatCat.of x) := by
  rcases x with ⟨n, false | true⟩ | ⟨n, i | j⟩
  · rw [← endoRho_def, endoLift_rho]
    simp [hatEdge, rhoMor_def]
  · rw [← endoLam_def, endoLift_lam]
    simp [hatEdge, lamMor_def]
  · have hi : i.1 + 1 < n := by omega
    rw [← endoGen_def, endoLift_gen, endPhi_eq_lift]
    have hL : symmInvTensorHom (hatEdge (.inr ⟨n, .inl i⟩)) =
        ⟨i.1 + 2 + (n - 2 - i.1), i.1 + 2 + (n - 2 - i.1),
          pequivTensor (pequivTensor (PEquiv.refl (Fin i.1))
            (Equiv.swap (0 : Fin 2) 1).toPEquiv) (PEquiv.refl (Fin (n - 2 - i.1)))⟩ := by
      simp only [hatEdge, hatSGen, symmInvTensorHom.map_tensor, symmInvTensorHom.map_idMor,
        symmInvTensorHom_of, symmInvTensorEval_cross, idMor_eq_mk, swapMor_def, tensor_mk_mk]
    rw [hL]
    simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
      FreeMonoid.lift_eval_of, symmInvEval_inl, val_endMonoidMulEquiv_symm]
    refine ext_of_natEq (by dsimp; omega) (by dsimp; omega) fun x y ↦ ?_
    simp only [SymmetricInverseMonoid.mem_toPEquiv_sGen_iff, Fin.ext_iff,
      TauCeti.BraidGroup.val_transposition_apply, Fin.val_cast]
    have hx_decomp (z : Fin (i.1 + 2 + (n - 2 - i.1))) :
        (∃ (a : Fin i.1) (_ : a.1 < i.1), z = Fin.castAdd (n - 2 - i.1) (Fin.castAdd 2 a)) ∨
        z = Fin.castAdd (n - 2 - i.1) (Fin.natAdd i.1 0) ∨
        z = Fin.castAdd (n - 2 - i.1) (Fin.natAdd i.1 1) ∨
        (∃ (c : Fin (n - 2 - i.1)) (_ : c.1 < n - 2 - i.1), z = Fin.natAdd (i.1 + 2) c) := by
      cases z using Fin.addCases with
      | left zab => cases zab using Fin.addCases with
        | left a => exact .inl ⟨a, a.isLt, rfl⟩
        | right b => fin_cases b <;> [exact .inr (.inl rfl); exact .inr (.inr (.inl rfl))]
      | right c => exact .inr (.inr (.inr ⟨c, c.isLt, rfl⟩))
    rcases hx_decomp x with ⟨a, ha_lt, rfl⟩ | rfl | rfl | ⟨c, _hc_lt, rfl⟩ <;>
      rcases hx_decomp y with ⟨b, _hb_lt, rfl⟩ | rfl | rfl | ⟨d, _hd_lt, rfl⟩
    all_goals
      simp only [Fin.isValue, pequivTensor_castAdd, pequivTensor_natAdd, PEquiv.refl_apply,
        Equiv.toPEquiv_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, Option.map_some,
        Option.mem_def, Option.some.injEq, cod_mk, dom_mk,
        Fin.val_castAdd, Fin.val_natAdd, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.mod_succ,
        add_zero, Nat.add_eq_left, one_ne_zero, ↓reduceIte, Nat.add_left_cancel_iff,
        left_eq_ite_iff, Fin.ext_iff]
      try split_ifs
      all_goals try exact eq_comm
      all_goals (constructor <;> intro h <;> first | exact False.elim h | omega)
  · have hj : j.1 < n := j.isLt
    rw [← endoGen_def, endoLift_gen, endPhi_eq_lift]
    have hL : symmInvTensorHom (hatEdge (.inr ⟨n, .inr j⟩)) =
        ⟨j.1 + 1 + (n - 1 - j.1), j.1 + 1 + (n - 1 - j.1),
          pequivTensor (pequivTensor (PEquiv.refl (Fin j.1)) ⊥)
            (PEquiv.refl (Fin (n - 1 - j.1)))⟩ := by
      simp only [hatEdge, hatEGen, symmInvTensorHom.map_tensor, symmInvTensorHom.map_idMor,
        symmInvTensorHom_eCupCap, idMor_eq_mk, tensor_mk_mk]
    rw [hL]
    simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
      FreeMonoid.lift_eval_of, symmInvEval_inr, val_endMonoidMulEquiv_symm]
    refine ext_of_natEq (by dsimp; omega) (by dsimp; omega) fun x y ↦ ?_
    simp only [SymmetricInverseMonoid.mem_toPEquiv_eGen_iff, ne_eq, Fin.ext_iff, Fin.val_cast]
    have hx_decomp (z : Fin (j.1 + 1 + (n - 1 - j.1))) :
        (∃ (a : Fin j.1) (_ : a.1 < j.1), z = Fin.castAdd (n - 1 - j.1) (Fin.castAdd 1 a)) ∨
        z = Fin.castAdd (n - 1 - j.1) (Fin.natAdd j.1 0) ∨
        (∃ (c : Fin (n - 1 - j.1)) (_ : c.1 < n - 1 - j.1), z = Fin.natAdd (j.1 + 1) c) := by
      cases z using Fin.addCases with
      | left zaj => cases zaj using Fin.addCases with
        | left a => exact .inl ⟨a, a.isLt, rfl⟩
        | right b => rw [Fin.eq_zero b]; exact .inr (.inl rfl)
      | right c => exact .inr (.inr ⟨c, c.isLt, rfl⟩)
    rcases hx_decomp x with ⟨a, ha_lt, rfl⟩ | rfl | ⟨c, _hc_lt, rfl⟩ <;>
      rcases hx_decomp y with ⟨b, hb_lt, rfl⟩ | rfl | ⟨d, _hd_lt, rfl⟩ <;>
      simp only [mem_pequivTensor_castAdd_castAdd, mem_pequivTensor_natAdd_natAdd,
        not_mem_pequivTensor_castAdd_natAdd, not_mem_pequivTensor_natAdd_castAdd,
        PEquiv.refl_apply, PEquiv.bot_apply, Option.not_mem_none, Option.mem_some_iff,
        Fin.isValue, dom_mk, cod_mk, Fin.val_castAdd, Fin.val_natAdd,
        Fin.val_eq_zero, add_zero, Nat.add_left_cancel_iff, Fin.ext_iff,
        not_true_eq_false, false_and] <;>
      (constructor <;> intro h <;>
        first | exact False.elim h | ((try rcases h with ⟨_h1, h2⟩); omega))

private lemma symmInvTensorRels_sound :
    ∀ p ∈ symmInvTensorRels, symmInvTensorHom p.1 = symmInvTensorHom p.2 := by
  rintro ⟨u, v⟩ hp
  refine @SymmInvTensorRel.rec (fun a b _ ↦ symmInvTensorHom a = symmInvTensorHom b)
    ?_ ?_ ?_ ?_ ?_ u v hp
  · simpa only [symmInvTensorHom.map_comp, symmInvTensorHom_of,
      symmInvTensorEval_cross, symmInvTensorHom.map_idMor] using swapMor_comp_swapMor
  · simpa only [symmInvTensorHom.map_comp, symmInvTensorHom.map_tensor,
      symmInvTensorHom_of, symmInvTensorEval_cross, symmInvTensorHom.map_idMor] using braid_swapMor
  · simpa only [symmInvTensorHom.map_comp, symmInvTensorHom_of,
      symmInvTensorEval_cap, symmInvTensorEval_cup, symmInvTensorHom.map_idMor] using
      capMor_comp_cupMor
  · simpa only [symmInvTensorHom.map_comp, symmInvTensorHom.map_tensor,
      symmInvTensorHom_of, symmInvTensorEval_cross, symmInvTensorEval_cup,
      symmInvTensorHom.map_idMor] using swapMor_comp_cup_tensor_id
  · simpa only [symmInvTensorHom.map_comp, symmInvTensorHom.map_tensor,
      symmInvTensorHom_of, symmInvTensorEval_cap, symmInvTensorEval_cross,
      symmInvTensorHom.map_idMor] using cap_tensor_id_comp_swapMor

private lemma symmInvTensorRels_wf :
    ∀ p ∈ symmInvTensorRels, NatCat.dom p.1 = NatCat.dom p.2 ∧ NatCat.cod p.1 = NatCat.cod p.2 :=
  fun p hp ↦ ⟨by rw [← symmInvTensorHom.map_dom p.1, ← symmInvTensorHom.map_dom p.2,
      symmInvTensorRels_sound p hp],
    by rw [← symmInvTensorHom.map_cod p.1, ← symmInvTensorHom.map_cod p.2,
      symmInvTensorRels_sound p hp]⟩

private noncomputable def hatLift :
    NatCatHom (FreeNatCat (endoSrc (X := SymmInvGen)) endoTgt) FreeTensorI :=
  FreeNatCat.lift hatEdge
    (fun _ ↦ by rw [← symmInvTensorHom.map_dom, hA10_symmInv, NatCatHom.map_dom, FreeNatCat.dom_of])
    (fun _ ↦ by rw [← symmInvTensorHom.map_cod, hA10_symmInv, NatCatHom.map_cod, FreeNatCat.cod_of])

private lemma cast_idMor {a b : ℕ} (h : a = b) :
    (NatCat.idMor a : FreeTensorI) = NatCat.idMor b := by subst h; rfl

private lemma comp_idMor_eq (a : FreeTensorI) {k : ℕ} (h : NatCat.cod a = k) :
    NatCat.comp a (ι k) h = a := by subst h; exact NatCat.comp_idMor a

private lemma idMor_comp_eq (a : FreeTensorI) {k : ℕ} (h : NatCat.dom a = k) :
    NatCat.comp (ι k) a h.symm = a := by subst h; exact NatCat.idMor_comp a

private lemma hcomp_id_split {k : ℕ} (m r : ℕ) (f g : FreeTensorI)
    (hfc : NatCat.cod f = k) (hgd : NatCat.dom g = k)
    {h : NatCat.cod (tns (tns (ι m) f) (ι r)) = NatCat.dom (tns (tns (ι m) g) (ι r))} :
    NatCat.comp (tns (tns (ι m) f) (ι r)) (tns (tns (ι m) g) (ι r)) h =
      tns (tns (ι m) (NatCat.comp f g (hfc.trans hgd.symm))) (ι r) := by
  have hm : ι m = NatCat.comp (ι m) (ι m) rfl := (NatCat.idMor_comp _).symm
  have hr : ι r = NatCat.comp (ι r) (ι r) rfl := (NatCat.idMor_comp _).symm
  symm
  have h1 : tns (ι m) (NatCat.comp f g (hfc.trans hgd.symm)) =
      NatCat.comp (tns (ι m) f) (tns (ι m) g) (by simp [hfc, hgd]) := by
    conv_lhs => lhs; rw [hm]
    exact StrictNatTensorCat.tensor_comp rfl _
  rw [h1]; conv_lhs => rhs; rw [hr]
  exact StrictNatTensorCat.tensor_comp _ rfl

private lemma whisker_cross_eq_hat (m n : ℕ) :
    whiskerTensorEdge (dSrc := symmInvTensorSrc) (dTgt := symmInvTensorTgt) .cross m n =
      hatLift (endoGen (X := SymmInvGen) (m + 2 + n) (.inl ⟨m, by omega⟩)) := by
  rw [hatLift, endoGen_def, FreeNatCat.lift_of]
  simp only [hatEdge, hatSGen, whiskerTensorEdge_def]
  exact congrArg (tns (tns (ι m) (.of .cross))) (cast_idMor (by omega))

/-- Sliding `cup ⊕ ι₁` across `cross` modulo `tensorConGen symmInvTensorRels`. -/
theorem tensorConGen_cup_tensor_idMor :
    tensorConGen symmInvTensorRels
      (StrictNatTensorCat.tensor (.of .cup) (NatCat.idMor 1))
      (NatCat.comp (.of .cross) (StrictNatTensorCat.tensor (NatCat.idMor 1) (.of .cup))
        (by simp)) := by
  let X : FreeTensorI := .of .cross; let U : FreeTensorI := .of .cup
  have h3 : tensorConGen symmInvTensorRels
      (NatCat.comp (NatCat.comp X X (mkCompEq rfl)) (tns U (ι 1))
        (mkCompEq (by rw [NatCat.cod_comp]; simp [X, U])))
      (tns U (ι 1)) :=
    tensorConGen.trans (tensorConGen.comp_right (by simp [X, U]) (by simp [U])
      (tensorConGen.of (mem_symmInvTensorRels_iff.mpr .involution)))
      (by rw [idMor_comp_eq (tns U (ι 1)) (by simp [U])]; exact .refl _)
  refine tensorConGen.trans h3.symm ?_
  rw [NatCat.comp_assoc (hbc := mkCompEq (by simp [X, U]))]
  exact tensorConGen.comp_left (by simp [X]) (by simp [X])
    (tensorConGen.of (mem_symmInvTensorRels_iff.mpr .cross_cup))

/-- Sliding `cap ⊕ ι₁` across `cross` modulo `tensorConGen symmInvTensorRels`. -/
theorem tensorConGen_cap_tensor_idMor :
    tensorConGen symmInvTensorRels
      (StrictNatTensorCat.tensor (.of .cap) (NatCat.idMor 1))
      (NatCat.comp (StrictNatTensorCat.tensor (NatCat.idMor 1) (.of .cap)) (.of .cross)
        (by simp)) := by
  let X : FreeTensorI := .of .cross; let cap : FreeTensorI := .of .cap
  have h3 : tensorConGen symmInvTensorRels
      (NatCat.comp (tns cap (ι 1)) (NatCat.comp X X (mkCompEq rfl))
        (mkCompEq (by rw [NatCat.dom_comp]; simp [X, cap])))
      (tns cap (ι 1)) :=
    tensorConGen.trans (tensorConGen.comp_left (by simp [cap, X]) (by simp [cap])
      (tensorConGen.of (mem_symmInvTensorRels_iff.mpr .involution)))
      (by rw [comp_idMor_eq (tns cap (ι 1)) (by simp [cap])]; exact .refl _)
  refine tensorConGen.trans h3.symm ?_
  rw [← NatCat.comp_assoc (hab := mkCompEq (by simp [X, cap]))]
  exact tensorConGen.comp_right (by simp [cap, X]) (by simp [X])
    (tensorConGen.of (mem_symmInvTensorRels_iff.mpr .cap_cross))

/-- Step reduction of a whiskered `cup` edge `ι_m ⊕ cup ⊕ ι_{n+1}` to a whiskered `cross`
followed by `ι_{m+1} ⊕ cup ⊕ ι_n` modulo `tensorConGen symmInvTensorRels`. -/
theorem tensorConGen_whiskerTensorEdge_cup_succ (m n : ℕ) :
    tensorConGen symmInvTensorRels
      (whiskerTensorEdge (dSrc := symmInvTensorSrc) (dTgt := symmInvTensorTgt) .cup m (n + 1))
      (NatCat.comp
        (whiskerTensorEdge (dSrc := symmInvTensorSrc) (dTgt := symmInvTensorTgt) .cross m n)
        (whiskerTensorEdge (dSrc := symmInvTensorSrc) (dTgt := symmInvTensorTgt) .cup (m + 1) n)
        (by simp)) := by
  have h5 := tensorConGen.tensor_right (ι n)
    (tensorConGen.tensor_left (ι m) tensorConGen_cup_tensor_idMor)
  have hlhs : tns (tns (ι m) (tns (.of .cup) (ι 1))) (ι n) =
      whiskerTensorEdge (dSrc := symmInvTensorSrc) (dTgt := symmInvTensorTgt) .cup m (n + 1) := by
    simp only [whiskerTensorEdge_def, StrictNatTensorCat.tensor_assoc,
      StrictNatTensorCat.idMor_tensor_idMor, Nat.add_comm 1 n]
  have hrhs : tns (tns (ι m) (NatCat.comp (.of .cross) (tns (ι 1) (.of .cup)) (by simp))) (ι n) =
      NatCat.comp
        (whiskerTensorEdge (dSrc := symmInvTensorSrc) (dTgt := symmInvTensorTgt) .cross m n)
        (whiskerTensorEdge (dSrc := symmInvTensorSrc) (dTgt := symmInvTensorTgt) .cup (m + 1) n)
        (by simp) := by
    rw [← hcomp_id_split (k := 2) m n (.of .cross) (tns (ι 1) (.of .cup)) rfl (by simp)
      (h := by simp)]
    refine NatCat.comp_congr rfl ?_ _ _
    simp only [whiskerTensorEdge_def, ← StrictNatTensorCat.tensor_assoc,
      StrictNatTensorCat.idMor_tensor_idMor]
  dsimp only [tns, ι] at hlhs hrhs
  rwa [hlhs, hrhs] at h5

/-- Step reduction of a whiskered `cap` edge `ι_m ⊕ cap ⊕ ι_{n+1}` to `ι_{m+1} ⊕ cap ⊕ ι_n`
followed by a whiskered `cross` modulo `tensorConGen symmInvTensorRels`. -/
theorem tensorConGen_whiskerTensorEdge_cap_succ (m n : ℕ) :
    tensorConGen symmInvTensorRels
      (whiskerTensorEdge (dSrc := symmInvTensorSrc) (dTgt := symmInvTensorTgt) .cap m (n + 1))
      (NatCat.comp
        (whiskerTensorEdge (dSrc := symmInvTensorSrc) (dTgt := symmInvTensorTgt) .cap (m + 1) n)
        (whiskerTensorEdge (dSrc := symmInvTensorSrc) (dTgt := symmInvTensorTgt) .cross m n)
        (by simp)) := by
  have h5 := tensorConGen.tensor_right (ι n)
    (tensorConGen.tensor_left (ι m) tensorConGen_cap_tensor_idMor)
  have hlhs : tns (tns (ι m) (tns (.of .cap) (ι 1))) (ι n) =
      whiskerTensorEdge (dSrc := symmInvTensorSrc) (dTgt := symmInvTensorTgt) .cap m (n + 1) := by
    simp only [whiskerTensorEdge_def, StrictNatTensorCat.tensor_assoc,
      StrictNatTensorCat.idMor_tensor_idMor, Nat.add_comm 1 n]
  have hrhs : tns (tns (ι m) (NatCat.comp (tns (ι 1) (.of .cap)) (.of .cross) (by simp))) (ι n) =
      NatCat.comp
        (whiskerTensorEdge (dSrc := symmInvTensorSrc) (dTgt := symmInvTensorTgt) .cap (m + 1) n)
        (whiskerTensorEdge (dSrc := symmInvTensorSrc) (dTgt := symmInvTensorTgt) .cross m n)
        (by simp) := by
    rw [← hcomp_id_split (k := 2) m n (tns (ι 1) (.of .cap)) (.of .cross) (by simp) rfl
      (h := by simp)]
    refine NatCat.comp_congr ?_ rfl _ _
    simp only [whiskerTensorEdge_def, ← StrictNatTensorCat.tensor_assoc,
      StrictNatTensorCat.idMor_tensor_idMor]
  dsimp only [tns, ι] at hlhs hrhs
  rwa [hlhs, hrhs] at h5

private lemma hA11_symmInv (x : SymmInvTensorGen) (m n : ℕ) :
    ∃ u : FreeNatCat (endoSrc (X := SymmInvGen)) endoTgt,
      tensorConGen symmInvTensorRels (whiskerTensorEdge x m n) (hatLift u) := by
  cases x with
  | cross =>
    exact ⟨endoGen (m + 2 + n) (.inl ⟨m, by omega⟩), by rw [← whisker_cross_eq_hat]; exact .refl _⟩
  | cup =>
    induction n generalizing m with
    | zero =>
      exact ⟨endoRho m, by
        rw [show whiskerTensorEdge (dSrc := symmInvTensorSrc) (dTgt := symmInvTensorTgt) .cup m 0 =
          hatLift (endoRho m) by
            rw [hatLift, endoRho_def, FreeNatCat.lift_of]
            simp [whiskerTensorEdge_def, hatEdge]]
        exact .refl _⟩
    | succ n ih =>
      obtain ⟨u, hu⟩ := ih (m + 1)
      have hdom_u : NatCat.dom u = m + 2 + n := by
        rw [← hatLift.map_dom, ← (tensorConGen.dom_cod_eq symmInvTensorRels_wf hu).1]
        simp [Nat.add_assoc]
      refine ⟨NatCat.comp (endoGen (X := SymmInvGen) (m + 2 + n) (.inl ⟨m, by omega⟩)) u
        (by simpa using hdom_u.symm),
        tensorConGen.trans (tensorConGen_whiskerTensorEdge_cup_succ m n) ?_⟩
      refine tensorConGen.trans (tensorConGen.comp_left (by simp [Nat.add_assoc])
        (by rw [hatLift.map_dom, hdom_u]; simp) hu) ?_
      rw [hatLift.map_comp]
      exact (NatCat.comp_congr (whisker_cross_eq_hat m n) rfl _ _) ▸ .refl _
  | cap =>
    induction n generalizing m with
    | zero =>
      exact ⟨endoLam m, by
        rw [show whiskerTensorEdge (dSrc := symmInvTensorSrc) (dTgt := symmInvTensorTgt) .cap m 0 =
          hatLift (endoLam m) by
            rw [hatLift, endoLam_def, FreeNatCat.lift_of]
            simp [whiskerTensorEdge_def, hatEdge]]
        exact .refl _⟩
    | succ n ih =>
      obtain ⟨u, hu⟩ := ih (m + 1)
      have hcod_u : NatCat.cod u = m + 2 + n := by
        rw [← hatLift.map_cod, ← (tensorConGen.dom_cod_eq symmInvTensorRels_wf hu).2]
        simp [Nat.add_assoc]
      refine ⟨NatCat.comp u (endoGen (X := SymmInvGen) (m + 2 + n) (.inl ⟨m, by omega⟩))
        (by simpa using hcod_u),
        tensorConGen.trans (tensorConGen_whiskerTensorEdge_cap_succ m n) ?_⟩
      refine tensorConGen.trans (tensorConGen.comp_right (by simp [Nat.add_assoc])
        (by rw [hatLift.map_cod, hcod_u]; simp) hu) ?_
      rw [hatLift.map_comp]
      exact (NatCat.comp_congr rfl (whisker_cross_eq_hat m n) _ _) ▸ .refl _

private lemma hdisj_comm_zero (k₁ d k₂ : ℕ) (f g : FreeTensorI)
    (hfd : NatCat.dom f = k₁) (hfc : NatCat.cod f = k₁)
    (hgd : NatCat.dom g = k₂) (hgc : NatCat.cod g = k₂)
    {h₁ : NatCat.cod (tns f (ι (d + k₂))) = NatCat.dom (tns (ι (k₁ + d)) g)}
    {h₂ : NatCat.cod (tns (ι (k₁ + d)) g) = NatCat.dom (tns f (ι (d + k₂)))} :
    NatCat.comp (tns f (ι (d + k₂))) (tns (ι (k₁ + d)) g) h₁ =
      NatCat.comp (tns (ι (k₁ + d)) g) (tns f (ι (d + k₂))) h₂ := by
  have hl : NatCat.comp (tns f (tns (ι d) (ι k₂))) (tns (ι k₁) (tns (ι d) g))
      (mkCompEq (by simp [hfc, hgd])) = tns f (tns (ι d) g) := by
    refine (StrictNatTensorCat.tensor_comp (mkCompEq (by simp [hfc]))
      (mkCompEq (by simp [hgd]))).symm.trans ?_
    congr 1
    · exact comp_idMor_eq f hfc
    · dsimp only [tns, ι]; rw [← StrictNatTensorCat.tensor_comp rfl (mkCompEq (by simp [hgd])),
        idMor_comp_eq (ι d) (NatCat.dom_idMor d), idMor_comp_eq g hgd]
  have hr : NatCat.comp (tns (ι k₁) (tns (ι d) g)) (tns f (tns (ι d) (ι k₂)))
      (mkCompEq (by simp [hfd, hgc])) = tns f (tns (ι d) g) := by
    refine (StrictNatTensorCat.tensor_comp (mkCompEq (by simp [hfd]))
      (mkCompEq (by simp [hgc]))).symm.trans ?_
    congr 1
    · exact idMor_comp_eq f hfd
    · dsimp only [tns, ι]; rw [← StrictNatTensorCat.tensor_comp rfl (mkCompEq (by simp [hgc])),
        comp_idMor_eq (ι d) (NatCat.cod_idMor d), comp_idMor_eq g hgc]
  have h1 : tns f (ι (d + k₂)) = tns f (tns (ι d) (ι k₂)) := by
    dsimp only [tns, ι]; rw [StrictNatTensorCat.idMor_tensor_idMor]
  have h2 : tns (ι (k₁ + d)) g = tns (ι k₁) (tns (ι d) g) := by
    dsimp only [tns, ι]
    rw [← StrictNatTensorCat.idMor_tensor_idMor, StrictNatTensorCat.tensor_assoc]
  exact (NatCat.comp_congr h1 h2 h₁ _).trans
    ((hl.trans hr.symm).trans (NatCat.comp_congr h2.symm h1.symm _ h₂))

private lemma hdisj_comm (a k₁ d k₂ r : ℕ) (f g : FreeTensorI)
    (hfd : NatCat.dom f = k₁) (hfc : NatCat.cod f = k₁)
    (hgd : NatCat.dom g = k₂) (hgc : NatCat.cod g = k₂)
    {h₁ : NatCat.cod (tns (tns (ι a) f) (ι (d + k₂ + r))) =
      NatCat.dom (tns (tns (ι (a + k₁ + d)) g) (ι r))}
    {h₂ : NatCat.cod (tns (tns (ι (a + k₁ + d)) g) (ι r)) =
      NatCat.dom (tns (tns (ι a) f) (ι (d + k₂ + r)))} :
    NatCat.comp (tns (tns (ι a) f) (ι (d + k₂ + r))) (tns (tns (ι (a + k₁ + d)) g) (ι r)) h₁ =
      NatCat.comp (tns (tns (ι (a + k₁ + d)) g) (ι r)) (tns (tns (ι a) f) (ι (d + k₂ + r))) h₂ := by
  have h1 : tns (tns (ι a) f) (ι (d + k₂ + r)) = tns (tns (ι a) (tns f (ι (d + k₂)))) (ι r) := by
    dsimp only [tns, ι]
    simp only [← StrictNatTensorCat.idMor_tensor_idMor (d + k₂) r,
      StrictNatTensorCat.tensor_assoc]
  have h2 : tns (tns (ι (a + k₁ + d)) g) (ι r) =
      tns (tns (ι a) (tns (ι (k₁ + d)) g)) (ι r) := by
    dsimp only [tns, ι]
    simp only [Nat.add_assoc, ← StrictNatTensorCat.idMor_tensor_idMor a (k₁ + d),
      StrictNatTensorCat.tensor_assoc]
  refine (NatCat.comp_congr h1 h2 h₁ (mkCompEq (by simp [hfc, hgd, Nat.add_assoc]))).trans ?_
  have hc1 : NatCat.comp (tns (tns (ι a) (tns f (ι (d + k₂)))) (ι r))
        (tns (tns (ι a) (tns (ι (k₁ + d)) g)) (ι r))
        (by simp [hfc, hgd, Nat.add_assoc]) =
      tns (tns (ι a) (NatCat.comp (tns f (ι (d + k₂))) (tns (ι (k₁ + d)) g)
        (by simp [hfc, hgd, Nat.add_assoc]))) (ι r) :=
    hcomp_id_split (k := k₁ + d + k₂) a r _ _ (by simp [hfc, Nat.add_assoc])
      (by simp [hgd, Nat.add_assoc])
  have hc2 : NatCat.comp (tns (tns (ι a) (tns (ι (k₁ + d)) g)) (ι r))
        (tns (tns (ι a) (tns f (ι (d + k₂)))) (ι r))
        (by simp [hgc, hfd, Nat.add_assoc]) =
      tns (tns (ι a) (NatCat.comp (tns (ι (k₁ + d)) g) (tns f (ι (d + k₂)))
        (by simp [hgc, hfd, Nat.add_assoc]))) (ι r) :=
    hcomp_id_split (k := k₁ + d + k₂) a r _ _ (by simp [hgc, Nat.add_assoc])
      (by simp [hfd, Nat.add_assoc])
  have hmid :
      NatCat.comp (tns f (ι (d + k₂))) (tns (ι (k₁ + d)) g) (by simp [hfc, hgd, Nat.add_assoc]) =
      NatCat.comp (tns (ι (k₁ + d)) g) (tns f (ι (d + k₂))) (by simp [hgc, hfd, Nat.add_assoc]) :=
    hdisj_comm_zero k₁ d k₂ f g hfd hfc hgd hgc
  rw [hc1, hmid, ← hc2]
  exact NatCat.comp_congr h2.symm h1.symm _ h₂

private lemma hbraid_split (a r : ℕ) (p q s : FreeTensorI)
    (hpc : NatCat.cod p = 3) (hqd : NatCat.dom q = 3)
    (hqc : NatCat.cod q = 3) (hsd : NatCat.dom s = 3)
    {h₁ : NatCat.cod (tns (tns (ι a) p) (ι r)) = NatCat.dom (tns (tns (ι a) q) (ι r))}
    {h₂ : NatCat.cod (NatCat.comp (tns (tns (ι a) p) (ι r)) (tns (tns (ι a) q) (ι r)) h₁) =
      NatCat.dom (tns (tns (ι a) s) (ι r))} :
    NatCat.comp (NatCat.comp (tns (tns (ι a) p) (ι r)) (tns (tns (ι a) q) (ι r)) h₁)
      (tns (tns (ι a) s) (ι r)) h₂ =
    tns (tns (ι a) (NatCat.comp (NatCat.comp p q (hpc.trans hqd.symm)) s (by simp [hqc, hsd])))
      (ι r) :=
  (NatCat.comp_congr (hcomp_id_split a r p q hpc hqd)
    (rfl : tns (tns (ι a) s) (ι r) = _) h₂
    (mkCompEq (by simp [hqc, hsd]))).trans
    (hcomp_id_split a r (NatCat.comp p q _) s (by simp [hqc]) hsd)

private lemma hdisj_hat (i k₁ j k₂ n : ℕ) (f g : FreeTensorI)
    (hfd : NatCat.dom f = k₁) (hfc : NatCat.cod f = k₁)
    (hgd : NatCat.dom g = k₂) (hgc : NatCat.cod g = k₂) (hij : i + k₁ ≤ j) (hjn : j + k₂ ≤ n)
    {h₁ : NatCat.cod (tns (tns (ι i) f) (ι (n - k₁ - i))) =
      NatCat.dom (tns (tns (ι j) g) (ι (n - k₂ - j)))}
    {h₂ : NatCat.cod (tns (tns (ι j) g) (ι (n - k₂ - j))) =
      NatCat.dom (tns (tns (ι i) f) (ι (n - k₁ - i)))} :
    NatCat.comp (tns (tns (ι i) f) (ι (n - k₁ - i))) (tns (tns (ι j) g) (ι (n - k₂ - j))) h₁ =
      NatCat.comp (tns (tns (ι j) g) (ι (n - k₂ - j))) (tns (tns (ι i) f) (ι (n - k₁ - i))) h₂ := by
  have hd : j = i + k₁ + (j - (i + k₁)) := by omega
  have hr1 : n - k₁ - i = (j - (i + k₁)) + k₂ + (n - k₂ - j) := by omega
  have ha := congrArg (fun x ↦ tns (tns (ι i) f) (ι x)) hr1
  have hb := congrArg (fun x ↦ tns (tns (ι x) g) (ι (n - k₂ - j))) hd
  exact (NatCat.comp_congr ha hb h₁ (mkCompEq (by simp [hfc]; omega))).trans
    ((hdisj_comm i k₁ (j - (i + k₁)) k₂ (n - k₂ - j) f g hfd hfc hgd hgc).trans
      (NatCat.comp_congr hb.symm ha.symm (mkCompEq (by simp [hgc]; omega)) h₂))

private lemma hA12_symmInvRel {n : ℕ} {a b : FreeMonoid (SymmInvGen n)} (h : symmInvRels n a b) :
    tensorConGen symmInvTensorRels (hatLift (embedWord n a)) (hatLift (embedWord n b)) := by
  let X : FreeTensorI := .of .cross; let U : FreeTensorI := .of .cup
  let cap : FreeTensorI := .of .cap
  have hof (g : SymmInvGen n) : hatLift (embedWord n (.of g)) = hatEdge (.inr ⟨n, g⟩) := by
    rw [hatLift, embedWord_of, endoGen_def, FreeNatCat.lift_of]
  have hmul {u v : FreeMonoid (SymmInvGen n)} {f g : FreeTensorI}
      (hf : hatLift (embedWord n u) = f) (hg : hatLift (embedWord n v) = g)
      (hfg : NatCat.cod f = NatCat.dom g) :
      hatLift (embedWord n (u * v)) = NatCat.comp f g hfg :=
    (embedWord_mul n u v ▸ hatLift.map_comp _).trans (NatCat.comp_congr hf hg _ hfg)
  have hwrap (m r : ℕ) {f g : FreeTensorI} (hf : tensorConGen symmInvTensorRels f g) :
      tensorConGen symmInvTensorRels (tns (tns (ι m) f) (ι r)) (tns (tns (ι m) g) (ι r)) :=
    tensorConGen.tensor_right _ (tensorConGen.tensor_left _ hf)
  have h_split (i : Fin (n - 1)) :
      hatEGen n (TauCeti.BraidGroup.strand i) =
        tns (tns (ι i.1) (tns eCupCap (ι 1))) (ι (n - 2 - i.1)) ∧
      hatEGen n (TauCeti.BraidGroup.strandSucc i) =
        tns (tns (ι i.1) (tns (ι 1) eCupCap)) (ι (n - 2 - i.1)) := by
    refine ⟨?_, ?_⟩ <;> dsimp only [hatEGen, tns, ι]
    · rw [cast_idMor (TauCeti.BraidGroup.val_strand i),
        cast_idMor (by rw [TauCeti.BraidGroup.val_strand i]; omega :
          n - 1 - (TauCeti.BraidGroup.strand i).1 = 1 + (n - 2 - i.1)),
        ← StrictNatTensorCat.idMor_tensor_idMor 1 (n - 2 - i.1),
        ← StrictNatTensorCat.tensor_assoc, ← StrictNatTensorCat.tensor_assoc]
    · rw [cast_idMor (TauCeti.BraidGroup.val_strandSucc i),
        cast_idMor (by rw [TauCeti.BraidGroup.val_strandSucc i]; omega :
          n - 1 - (TauCeti.BraidGroup.strandSucc i).1 = n - 2 - i.1),
        ← StrictNatTensorCat.idMor_tensor_idMor i.1 1,
        StrictNatTensorCat.tensor_assoc (ι i.1) (ι 1) eCupCap]
  cases h with
  | in1 i =>
    rw [hmul (hof _) (hof _) rfl, embedWord_one, hatLift.map_idMor]; simp only [hatEdge, hatSGen]
    rw [hcomp_id_split i.1 (n - 2 - i.1) X X rfl rfl]
    refine tensorConGen.trans (hwrap i.1 (n - 2 - i.1)
      (tensorConGen.of (mem_symmInvTensorRels_iff.mpr .involution))) ?_
    dsimp only [tns, ι]; simp only [StrictNatTensorCat.idMor_tensor_idMor]
    rw [cast_idMor (by omega : i.1 + 2 + (n - 2 - i.1) = n)]; exact .refl _
  | @in2 i j hij =>
    rw [hmul (hof _) (hof _)
        (mkCompEq (by simp [hatEdge, hatSGen]; omega)),
      hmul (hof _) (hof _)
        (mkCompEq (by simp [hatEdge, hatSGen]; omega))]
    simp only [hatEdge, hatSGen]
    rcases hij with h | h
    · exact (hdisj_hat i.1 2 j.1 2 n X X rfl rfl rfl rfl (by omega) (by omega)) ▸ .refl _
    · exact (hdisj_hat j.1 2 i.1 2 n X X rfl rfl rfl rfl (by omega) (by omega)).symm ▸ .refl _
  | @in3 i j hij =>
    rw [hmul (hmul (hof _) (hof _) (mkCompEq (by simp [hatEdge, hatSGen]; omega)))
        (hof _) (mkCompEq (by simp [hatEdge, hatSGen]; omega)),
      hmul (hmul (hof _) (hof _) (mkCompEq (by simp [hatEdge, hatSGen]; omega)))
        (hof _) (mkCompEq (by simp [hatEdge, hatSGen]; omega))]
    simp only [hatEdge, hatSGen]
    have hbl (a r : ℕ) (k : Fin (n - 1)) (ha : a = k.1) (hs : a + 3 + r = n) :
        tns (tns (ι k.1) X) (ι (n - 2 - k.1)) = tns (tns (ι a) (tns X (ι 1))) (ι r) := by
      subst ha; dsimp only [tns, ι]; rw [cast_idMor (by omega : n - 2 - k.1 = 1 + r),
        ← StrictNatTensorCat.idMor_tensor_idMor 1 r, ← StrictNatTensorCat.tensor_assoc,
        ← StrictNatTensorCat.tensor_assoc]
    have hbr (a r : ℕ) (k : Fin (n - 1)) (hk : a + 1 = k.1) (hs : a + 3 + r = n) :
        tns (tns (ι k.1) X) (ι (n - 2 - k.1)) = tns (tns (ι a) (tns (ι 1) X)) (ι r) := by
      dsimp only [tns, ι]; rw [cast_idMor hk.symm, ← StrictNatTensorCat.idMor_tensor_idMor a 1,
        StrictNatTensorCat.tensor_assoc (ι a) (ι 1) X, cast_idMor (by omega : n - 2 - k.1 = r)]
    rcases hij with h | h
    · have hi := hbl i.1 (n - 3 - i.1) i rfl (by omega)
      have hj := hbr i.1 (n - 3 - i.1) j h (by omega)
      have hL : NatCat.comp (NatCat.comp (tns (tns (ι i.1) X) (ι (n - 2 - i.1)))
            (tns (tns (ι j.1) X) (ι (n - 2 - j.1))) (by simp [X]; omega))
            (tns (tns (ι i.1) X) (ι (n - 2 - i.1))) (by simp [X]; omega) =
          tns (tns (ι i.1) (NatCat.comp (NatCat.comp (tns X (ι 1)) (tns (ι 1) X) (by simp [X]))
            (tns X (ι 1)) (by simp [X]))) (ι (n - 3 - i.1)) :=
        (NatCat.comp_congr (NatCat.comp_congr hi hj _ (by simp [X])) hi _ (by simp [X])).trans
          (hbraid_split _ _ _ _ _ rfl rfl rfl rfl)
      have hR : NatCat.comp (NatCat.comp (tns (tns (ι j.1) X) (ι (n - 2 - j.1)))
            (tns (tns (ι i.1) X) (ι (n - 2 - i.1))) (by simp [X]; omega))
            (tns (tns (ι j.1) X) (ι (n - 2 - j.1))) (by simp [X]; omega) =
          tns (tns (ι i.1) (NatCat.comp (NatCat.comp (tns (ι 1) X) (tns X (ι 1)) (by simp [X]))
            (tns (ι 1) X) (by simp [X]))) (ι (n - 3 - i.1)) :=
        (NatCat.comp_congr (NatCat.comp_congr hj hi _ (by simp [X])) hj _ (by simp [X])).trans
          (hbraid_split _ _ _ _ _ rfl rfl rfl rfl)
      rw [hL, hR]
      exact hwrap i.1 (n - 3 - i.1) (tensorConGen.of (mem_symmInvTensorRels_iff.mpr .braid))
    · have hj := hbl j.1 (n - 3 - j.1) j rfl (by omega)
      have hi := hbr j.1 (n - 3 - j.1) i h (by omega)
      have hL : NatCat.comp (NatCat.comp (tns (tns (ι i.1) X) (ι (n - 2 - i.1)))
            (tns (tns (ι j.1) X) (ι (n - 2 - j.1))) (by simp [X]; omega))
            (tns (tns (ι i.1) X) (ι (n - 2 - i.1))) (by simp [X]; omega) =
          tns (tns (ι j.1) (NatCat.comp (NatCat.comp (tns (ι 1) X) (tns X (ι 1)) (by simp [X]))
            (tns (ι 1) X) (by simp [X]))) (ι (n - 3 - j.1)) :=
        (NatCat.comp_congr (NatCat.comp_congr hi hj _ (by simp [X])) hi _ (by simp [X])).trans
          (hbraid_split _ _ _ _ _ rfl rfl rfl rfl)
      have hR : NatCat.comp (NatCat.comp (tns (tns (ι j.1) X) (ι (n - 2 - j.1)))
            (tns (tns (ι i.1) X) (ι (n - 2 - i.1))) (by simp [X]; omega))
            (tns (tns (ι j.1) X) (ι (n - 2 - j.1))) (by simp [X]; omega) =
          tns (tns (ι j.1) (NatCat.comp (NatCat.comp (tns X (ι 1)) (tns (ι 1) X) (by simp [X]))
            (tns X (ι 1)) (by simp [X]))) (ι (n - 3 - j.1)) :=
        (NatCat.comp_congr (NatCat.comp_congr hj hi _ (by simp [X])) hj _ (by simp [X])).trans
          (hbraid_split _ _ _ _ _ rfl rfl rfl rfl)
      rw [hL, hR]
      exact hwrap j.1 (n - 3 - j.1)
        (tensorConGen.of (mem_symmInvTensorRels_iff.mpr .braid)).symm
  | in4 i =>
    rw [hmul (hof _) (hof _) (mkCompEq (by simp [hatEdge, hatEGen])), hof]
    simp only [hatEdge, hatEGen]
    rw [hcomp_id_split i.1 (n - 1 - i.1) eCupCap eCupCap cod_eCupCap dom_eCupCap]
    refine hwrap i.1 (n - 1 - i.1) ?_
    let uCapCup : FreeTensorI := NatCat.comp (.of .cap) (.of .cup) (mkCompEq (by simp))
    have huCapCup_dom : NatCat.dom uCapCup = 0 := (NatCat.dom_comp _).trans (by simp)
    have huCapCup_cod : NatCat.cod uCapCup = 0 := (NatCat.cod_comp _).trans (by simp)
    have he1 : NatCat.comp eCupCap eCupCap (cod_eCupCap.trans dom_eCupCap.symm) =
        NatCat.comp (.of .cup) (NatCat.comp (.of .cap) eCupCap (mkCompEq (by simp)))
          (mkCompEq (by simp)) := by
      dsimp only [eCupCap]
      exact NatCat.comp_assoc (a := (.of .cup : FreeTensorI)) (b := .of .cap)
        (c := NatCat.comp (.of .cup) (.of .cap) (mkCompEq rfl))
        (mkCompEq (by simp)) (mkCompEq (by simp))
    have he2 : NatCat.comp (.of .cap) eCupCap (mkCompEq (by simp)) =
        NatCat.comp uCapCup (.of .cap) (mkCompEq (by simp [huCapCup_cod])) := by
      dsimp only [eCupCap, uCapCup]
      exact (NatCat.comp_assoc (a := (.of .cap : FreeTensorI)) (b := .of .cup)
        (c := .of .cap) (mkCompEq (by simp)) (mkCompEq (by simp))).symm
    have hecc : NatCat.comp eCupCap eCupCap (cod_eCupCap.trans dom_eCupCap.symm) =
        NatCat.comp (.of .cup)
          (NatCat.comp uCapCup (.of .cap) (mkCompEq (by simp [huCapCup_cod])))
          (mkCompEq (by simp [huCapCup_dom])) :=
      he1.trans (NatCat.comp_congr rfl he2 _ _)
    rw [hecc]
    have hr : tensorConGen symmInvTensorRels
        (NatCat.comp uCapCup (.of .cap) (mkCompEq (by simp [huCapCup_cod])))
        (NatCat.comp (NatCat.idMor 0) (.of .cap) (mkCompEq (by simp))) :=
      tensorConGen.comp_right (by simp [huCapCup_cod]) (by simp)
        (tensorConGen.of (mem_symmInvTensorRels_iff.mpr .cap_cup))
    have hfinal :
        NatCat.comp (.of .cup)
          (NatCat.comp (NatCat.idMor 0) (.of .cap) (mkCompEq (by simp)))
          (mkCompEq (by simp)) = eCupCap :=
      NatCat.comp_congr rfl (idMor_comp_eq (.of .cap) (by simp)) _ (mkCompEq (by simp))
    exact tensorConGen.trans
      (tensorConGen.comp_left (by simp [huCapCup_dom]) (by simp) hr)
      (by rw [hfinal]; exact tensorConGen.refl eCupCap)
  | in5 i j =>
    rw [hmul (hof _) (hof _) (mkCompEq (by simp [hatEdge, hatEGen]; omega)),
      hmul (hof _) (hof _) (mkCompEq (by simp [hatEdge, hatEGen]; omega))]
    simp only [hatEdge, hatEGen]
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact (hdisj_hat i.1 1 j.1 1 n eCupCap eCupCap dom_eCupCap cod_eCupCap
        dom_eCupCap cod_eCupCap (by omega) (by omega)) ▸ .refl _
    · rw [Fin.ext heq]; exact .refl _
    · exact (hdisj_hat j.1 1 i.1 1 n eCupCap eCupCap dom_eCupCap cod_eCupCap
        dom_eCupCap cod_eCupCap (by omega) (by omega)).symm ▸ .refl _
  | @in6 i j h1 h2 =>
    rw [hmul (hof _) (hof _) (mkCompEq (by simp [hatEdge, hatSGen, hatEGen]; omega)),
      hmul (hof _) (hof _) (mkCompEq (by simp [hatEdge, hatSGen, hatEGen]; omega))]
    simp only [hatEdge, hatSGen, hatEGen]
    have hne1 : j.1 ≠ i.1 := fun h ↦ h1 (Fin.ext (by simp [h]))
    have hne2 : j.1 ≠ i.1 + 1 := fun h ↦ h2 (Fin.ext (by simp [h]))
    rcases Nat.lt_or_gt_of_ne hne1 with hlt | hgt
    · exact (hdisj_hat j.1 1 i.1 2 n eCupCap X dom_eCupCap cod_eCupCap rfl rfl
        (by omega) (by omega)).symm ▸ .refl _
    · exact (hdisj_hat i.1 2 j.1 1 n X eCupCap rfl rfl dom_eCupCap cod_eCupCap
        (by omega) (by omega)) ▸ .refl _
  | in7 i =>
    rw [hmul (hof _) (hof _)
        (mkCompEq (by simp [hatEdge, hatSGen, hatEGen, TauCeti.BraidGroup.val_strand]; omega)),
      hmul (hof _) (hof _)
        (mkCompEq (by simp [hatEdge, hatSGen, hatEGen, TauCeti.BraidGroup.val_strandSucc]; omega))]
    simp only [hatEdge, hatSGen]
    have hL : NatCat.comp (tns (tns (ι i.1) X) (ι (n - 2 - i.1)))
          (hatEGen n (TauCeti.BraidGroup.strand i))
          (mkCompEq (by simp [X, hatEGen, TauCeti.BraidGroup.val_strand]; omega)) =
        tns (tns (ι i.1) (NatCat.comp X (tns eCupCap (ι 1))
          (mkCompEq (by simp [X])))) (ι (n - 2 - i.1)) :=
      (NatCat.comp_congr rfl (h_split i).1
        (mkCompEq (by simp [X, hatEGen, TauCeti.BraidGroup.val_strand]; omega))
        (mkCompEq (by simp [X]))).trans
        (hcomp_id_split (k := 2) i.1 (n - 2 - i.1) X (tns eCupCap (ι 1)) rfl (by simp)
          (h := mkCompEq (by simp [X])))
    have hR : NatCat.comp (hatEGen n (TauCeti.BraidGroup.strandSucc i))
          (tns (tns (ι i.1) X) (ι (n - 2 - i.1)))
          (mkCompEq (by simp [X, hatEGen, TauCeti.BraidGroup.val_strandSucc]; omega)) =
        tns (tns (ι i.1) (NatCat.comp (tns (ι 1) eCupCap) X
          (mkCompEq (by simp [X])))) (ι (n - 2 - i.1)) :=
      (NatCat.comp_congr (h_split i).2 rfl
        (mkCompEq (by simp [X, hatEGen, TauCeti.BraidGroup.val_strandSucc]; omega))
        (mkCompEq (by simp [X]))).trans
        (hcomp_id_split (k := 2) i.1 (n - 2 - i.1) (tns (ι 1) eCupCap) X (by simp) rfl
          (h := mkCompEq (by simp [X])))
    rw [hL, hR]
    refine hwrap i.1 (n - 2 - i.1) ?_
    have he1I : tns eCupCap (ι 1) =
        NatCat.comp (tns U (ι 1)) (tns cap (ι 1)) (mkCompEq (by simp [U, cap])) := by
      conv_lhs => rhs; rw [show ι 1 = NatCat.comp (ι 1) (ι 1) rfl from (NatCat.idMor_comp _).symm]
      exact StrictNatTensorCat.tensor_comp (mkCompEq (by simp)) rfl
    have hIe1 : tns (ι 1) eCupCap =
        NatCat.comp (tns (ι 1) U) (tns (ι 1) cap) (mkCompEq (by simp [U, cap])) := by
      conv_lhs => lhs; rw [show ι 1 = NatCat.comp (ι 1) (ι 1) rfl from (NatCat.idMor_comp _).symm]
      exact StrictNatTensorCat.tensor_comp rfl (mkCompEq (by simp))
    have hL2 : NatCat.comp X (tns eCupCap (ι 1)) (mkCompEq (by simp [X])) =
        NatCat.comp (NatCat.comp X (tns U (ι 1)) (mkCompEq (by simp [X, U])))
          (tns cap (ι 1)) (mkCompEq (by simp [X, U, cap])) :=
      (NatCat.comp_congr rfl he1I _ _).trans
        (NatCat.comp_assoc (a := X) (b := tns U (ι 1)) (c := tns cap (ι 1)) _ _).symm
    have hR2 : NatCat.comp (tns (ι 1) eCupCap) X (mkCompEq (by simp [X])) =
        NatCat.comp (tns (ι 1) U)
          (NatCat.comp (tns (ι 1) cap) X (mkCompEq (by simp [X, cap])))
          (mkCompEq (by simp [X, U, cap])) :=
      (NatCat.comp_congr hIe1 rfl _ _).trans
        (NatCat.comp_assoc (a := tns (ι 1) U) (b := tns (ι 1) cap) (c := X) _ _)
    rw [hL2, hR2]
    refine tensorConGen.trans
      (tensorConGen.comp_right (by dsimp only [X, U, cap]; simp) (by dsimp only [U, cap]; simp)
        (tensorConGen.of (mem_symmInvTensorRels_iff.mpr .cross_cup)))
      (tensorConGen.comp_left (by dsimp only [U, cap]; simp) (by dsimp only [X, U, cap]; simp)
        tensorConGen_cap_tensor_idMor)
  | in8 i =>
    rw [hmul (hmul (hof _) (hof _)
          (mkCompEq (by simp [hatEdge, hatEGen, TauCeti.BraidGroup.val_strand,
            TauCeti.BraidGroup.val_strandSucc]; omega)))
        (hof _)
        (mkCompEq (by simp [hatEdge, hatSGen, hatEGen,
          TauCeti.BraidGroup.val_strandSucc]; omega)),
      hmul (hof _) (hof _)
        (mkCompEq (by simp [hatEdge, hatEGen, TauCeti.BraidGroup.val_strand,
          TauCeti.BraidGroup.val_strandSucc]; omega))]
    simp only [hatEdge, hatSGen]
    have hL : NatCat.comp (NatCat.comp (hatEGen n (TauCeti.BraidGroup.strand i))
          (hatEGen n (TauCeti.BraidGroup.strandSucc i))
          (mkCompEq (by simp [hatEGen, TauCeti.BraidGroup.val_strand,
            TauCeti.BraidGroup.val_strandSucc]; omega)))
          (tns (tns (ι i.1) X) (ι (n - 2 - i.1)))
          (mkCompEq (by simp [X, hatEGen, TauCeti.BraidGroup.val_strandSucc]; omega)) =
        tns (tns (ι i.1) (NatCat.comp
          (NatCat.comp (tns eCupCap (ι 1)) (tns (ι 1) eCupCap) (mkCompEq (by simp)))
          X (mkCompEq (by simp [X])))) (ι (n - 2 - i.1)) :=
      (NatCat.comp_congr (NatCat.comp_congr (h_split i).1 (h_split i).2
          (mkCompEq (by simp [hatEGen, TauCeti.BraidGroup.val_strand,
            TauCeti.BraidGroup.val_strandSucc]; omega)) (mkCompEq (by simp))) rfl
        (mkCompEq (by simp [X, hatEGen, TauCeti.BraidGroup.val_strandSucc]; omega))
        (mkCompEq (by simp [X]))).trans <|
        (NatCat.comp_congr (hcomp_id_split (k := 2) i.1 (n - 2 - i.1) (tns eCupCap (ι 1))
          (tns (ι 1) eCupCap) (by simp) (by simp) (h := mkCompEq (by simp))) rfl
          (mkCompEq (by simp [X])) (mkCompEq (by simp [X]))).trans <|
        hcomp_id_split (k := 2) i.1 (n - 2 - i.1) _ X (by simp) rfl (h := mkCompEq (by simp [X]))
    have hR : NatCat.comp (hatEGen n (TauCeti.BraidGroup.strand i))
          (hatEGen n (TauCeti.BraidGroup.strandSucc i))
          (mkCompEq (by simp [hatEGen, TauCeti.BraidGroup.val_strand,
            TauCeti.BraidGroup.val_strandSucc]; omega)) =
        tns (tns (ι i.1) (NatCat.comp (tns eCupCap (ι 1)) (tns (ι 1) eCupCap)
          (mkCompEq (by simp)))) (ι (n - 2 - i.1)) :=
      (NatCat.comp_congr (h_split i).1 (h_split i).2
        (mkCompEq (by simp [hatEGen, TauCeti.BraidGroup.val_strand,
          TauCeti.BraidGroup.val_strandSucc]; omega)) (mkCompEq (by simp))).trans
        (hcomp_id_split (k := 2) i.1 (n - 2 - i.1) (tns eCupCap (ι 1)) (tns (ι 1) eCupCap)
          (by simp) (by simp) (h := mkCompEq (by simp)))
    rw [hL, hR]
    refine hwrap i.1 (n - 2 - i.1) ?_
    have hee : NatCat.comp (tns eCupCap (ι 1)) (tns (ι 1) eCupCap) (mkCompEq (by simp)) =
        NatCat.comp (tns U U) (tns cap cap) (mkCompEq (by simp [U, cap])) := by
      have h1 : NatCat.comp (tns eCupCap (ι 1)) (tns (ι 1) eCupCap) (mkCompEq (by simp)) =
          tns eCupCap eCupCap := by
        rw [← StrictNatTensorCat.tensor_comp (cod_eCupCap.trans (NatCat.dom_idMor 1).symm)
          ((NatCat.cod_idMor 1).trans dom_eCupCap.symm),
          comp_idMor_eq eCupCap cod_eCupCap, idMor_comp_eq eCupCap dom_eCupCap]
      rw [h1]
      dsimp only [U, cap, eCupCap]
      exact StrictNatTensorCat.tensor_comp
        (a := (FreeStrictTensorCat.of SymmInvTensorGen.cup : FreeTensorI))
        (b := (FreeStrictTensorCat.of SymmInvTensorGen.cap : FreeTensorI))
        (c := (FreeStrictTensorCat.of SymmInvTensorGen.cup : FreeTensorI))
        (d := (FreeStrictTensorCat.of SymmInvTensorGen.cap : FreeTensorI))
        (mkCompEq (by simp)) (mkCompEq (by simp))
    have hL2 : NatCat.comp (NatCat.comp (tns eCupCap (ι 1)) (tns (ι 1) eCupCap)
          (mkCompEq (by simp))) X (mkCompEq (by simp [X])) =
        NatCat.comp (tns U U) (NatCat.comp (tns cap cap) X (mkCompEq (by simp [X, cap])))
          (mkCompEq (by simp [U, cap, X])) :=
      (NatCat.comp_congr hee rfl _ _).trans
        (NatCat.comp_assoc (a := tns U U) (b := tns cap cap) (c := X) _ _)
    rw [hL2, hee]
    refine tensorConGen.comp_left (by simp [U, cap]) (by simp [U, cap]) ?_
    have hc1 : tns cap cap = NatCat.comp cap (tns (ι 1) cap) (mkCompEq (by simp [cap])) := by
      have h0 : tns (NatCat.comp cap (ι 1) (mkCompEq (by simp [cap])))
          (NatCat.comp (ι 0) cap (mkCompEq (by simp [cap]))) = tns cap cap := by
        rw [comp_idMor_eq cap (by simp [cap]), idMor_comp_eq cap (by simp [cap])]
      exact h0.symm.trans <|
        (StrictNatTensorCat.tensor_comp (a := cap) (b := ι 1) (c := ι 0) (d := cap)
          (mkCompEq (by simp [cap])) (mkCompEq (by simp [cap]))).trans
        (NatCat.comp_congr (StrictNatTensorCat.tensor_idMor_zero cap) rfl _ _)
    have hc2 : tns cap cap = NatCat.comp cap (tns cap (ι 1)) (mkCompEq (by simp [cap])) := by
      have h0 : tns (NatCat.comp (ι 0) cap (mkCompEq (by simp [cap])))
          (NatCat.comp cap (ι 1) (mkCompEq (by simp [cap]))) = tns cap cap := by
        rw [idMor_comp_eq cap (by simp [cap]), comp_idMor_eq cap (by simp [cap])]
      exact h0.symm.trans <|
        (StrictNatTensorCat.tensor_comp (a := ι 0) (b := cap) (c := cap) (d := ι 1)
          (mkCompEq (by simp [cap])) (mkCompEq (by simp [cap]))).trans
        (NatCat.comp_congr (StrictNatTensorCat.idMor_zero_tensor cap) rfl _ _)
    have hccL : NatCat.comp (tns cap cap) X (mkCompEq (by simp [X, cap])) =
        NatCat.comp cap (NatCat.comp (tns (ι 1) cap) X (mkCompEq (by simp [X, cap])))
          (mkCompEq (by simp [cap, X])) :=
      (NatCat.comp_congr hc1 rfl _ _).trans
        (NatCat.comp_assoc (a := cap) (b := tns (ι 1) cap) (c := X) _ _)
    rw [hccL, hc2]
    exact tensorConGen.comp_left (by simp [cap]) (by simp [cap]) tensorConGen_cap_tensor_idMor.symm

private inductive SymmInvEndoRel :
    FreeNatCat (endoSrc (X := SymmInvGen)) endoTgt →
    FreeNatCat (endoSrc (X := SymmInvGen)) endoTgt → Prop
  | a5_lr (n : ℕ) : SymmInvEndoRel
      (NatCat.comp (endoLam n) (endoRho n) ((cod_endoLam n).trans (dom_endoRho n).symm))
      (NatCat.idMor n)
  | a5_rl (n : ℕ) : SymmInvEndoRel
      (NatCat.comp (endoRho n) (endoLam n) ((cod_endoRho n).trans (dom_endoLam n).symm))
      (embedWord (n + 1) (.of (.inr (Fin.last n))))
  | a6 (n : ℕ) {u v : FreeMonoid (SymmInvGen n)} (h : symmInvRels n u v) :
      SymmInvEndoRel (embedWord n u) (embedWord n v)
  | a7_lam (n : ℕ) (x : SymmInvGen n) : SymmInvEndoRel
      (NatCat.comp (endoGen n x) (endoLam n) ((cod_endoGen n x).trans (dom_endoLam n).symm))
      (NatCat.comp (endoLam n) (embedWord (n + 1) (shiftGen n x))
        ((cod_endoLam n).trans (dom_embedWord (n + 1) _).symm))
  | a7_rho (n : ℕ) (x : SymmInvGen n) : SymmInvEndoRel
      (NatCat.comp (endoRho n) (endoGen n x) ((cod_endoRho n).trans (dom_endoGen n x).symm))
      (NatCat.comp (embedWord (n + 1) (shiftGen n x)) (endoRho n)
        ((cod_embedWord (n + 1) _).trans (dom_endoRho n).symm))

private lemma hA4_symmInv {u v : FreeNatCat (endoSrc (X := SymmInvGen)) endoTgt}
    (h : SymmInvEndoRel u v) :
    endoLift lamMor rhoMor dom_lamMor cod_lamMor dom_rhoMor cod_rhoMor endPhi u =
    endoLift lamMor rhoMor dom_lamMor cod_lamMor dom_rhoMor cod_rhoMor endPhi v := by
  let φ := endoLift lamMor rhoMor dom_lamMor cod_lamMor dom_rhoMor cod_rhoMor endPhi
  change φ u = φ v; cases h with
  | a5_lr n => exact (φ.map_comp _).trans <|
      (NatCat.comp_congr (endoLift_lam ..) (endoLift_rho ..) _ (by simp)).trans <|
      (lamMor_comp_rhoMor n).trans (φ.map_idMor n).symm
  | a5_rl n =>
    have hR : (endPhi (n + 1) (.of (.inr (Fin.last n)))).1 =
        ⟨n + 1, n + 1, (SymmetricInverseMonoid.eGen (Fin.last n)).toPEquiv⟩ := by
      rw [endPhi_eq_lift]; simp; rfl
    have hL : NatCat.comp (rhoMor n) (lamMor n) (by simp) =
        ⟨n + 1, n + 1, (castSuccPEquiv n).symm.trans (castSuccPEquiv n)⟩ :=
      (NatCat.comp_congr (rhoMor_eq_mk n) (lamMor_eq_mk n) _ rfl).trans (comp_mk_mk _ _)
    refine (φ.map_comp _).trans <|
      (NatCat.comp_congr (endoLift_rho ..) (endoLift_lam ..) _ (by simp)).trans <|
      hL.trans (.trans ?_ ((endoLift_embedWord ..).trans hR).symm)
    refine mk_ext_mem_iff fun x y ↦ ?_
    simp only [PEquiv.mem_trans, mem_castSuccPEquiv_symm_iff, mem_castSuccPEquiv_iff,
      SymmetricInverseMonoid.mem_toPEquiv_eGen_iff]
    exact ⟨by rintro ⟨z, rfl, rfl⟩; exact ⟨Fin.castSucc_ne_last z, rfl⟩,
      by rintro ⟨hx, rfl⟩; obtain ⟨z, rfl⟩ := Fin.exists_castSucc_eq.mpr hx; exact ⟨z, rfl, rfl⟩⟩
  | a6 n hp =>
    rw [endoLift_embedWord, endoLift_embedWord]
    exact congrArg Subtype.val ((hA3_symmInv n).2 _ _ |>.mpr (ConGen.Rel.of _ _ hp))
  | a7_lam n x =>
    have hL : (endPhi n (.of x)).1 = ⟨n, n, (symmInvEval n x).toPEquiv⟩ := by
      rw [endPhi_eq_lift]; simp
    have hR : (endPhi (n + 1) (shiftGen n x)).1 =
        ⟨n + 1, n + 1, (liftCastSucc (symmInvEval n x)).toPEquiv⟩ := by
      rw [endPhi_eq_lift]; simp [eval_shiftGen]
    have hLHS : NatCat.comp ⟨n, n, (symmInvEval n x).toPEquiv⟩ (lamMor n) (by simp) =
        ⟨n, n + 1, (symmInvEval n x).toPEquiv.trans (castSuccPEquiv n)⟩ :=
      (NatCat.comp_congr rfl (lamMor_eq_mk n) _ rfl).trans (comp_mk_mk _ _)
    have hRHS : NatCat.comp (lamMor n) ⟨n + 1, n + 1, (liftCastSucc (symmInvEval n x)).toPEquiv⟩
          (by simp) =
        ⟨n, n + 1, (castSuccPEquiv n).trans (liftCastSucc (symmInvEval n x)).toPEquiv⟩ :=
      (NatCat.comp_congr (lamMor_eq_mk n) rfl _ rfl).trans (comp_mk_mk _ _)
    refine (φ.map_comp _).trans <|
      (NatCat.comp_congr ((endoLift_gen ..).trans hL) (endoLift_lam ..) _ (by simp)).trans <|
      hLHS.trans (.trans ?_ ((φ.map_comp _).trans <|
        (NatCat.comp_congr (endoLift_lam ..) ((endoLift_embedWord ..).trans hR) _
          (by simp)).trans hRHS).symm)
    refine mk_ext_mem_iff fun a b ↦ ?_
    simp only [PEquiv.mem_trans, mem_castSuccPEquiv_iff, mem_toPEquiv_liftCastSucc_iff]
    refine ⟨by rintro ⟨z, haz, rfl⟩; exact ⟨Fin.castSucc a, rfl, .inl ⟨a, z, rfl, rfl, haz⟩⟩, ?_⟩
    rintro ⟨_, rfl, ⟨i, j, hi, rfl, hij⟩ | ⟨h, _⟩⟩
    · obtain rfl := Fin.castSucc_injective _ hi; exact ⟨j, hij, rfl⟩
    · exact absurd h (Fin.castSucc_ne_last a)
  | a7_rho n x =>
    have hL : (endPhi n (.of x)).1 = ⟨n, n, (symmInvEval n x).toPEquiv⟩ := by
      rw [endPhi_eq_lift]; simp
    have hR : (endPhi (n + 1) (shiftGen n x)).1 =
        ⟨n + 1, n + 1, (liftCastSucc (symmInvEval n x)).toPEquiv⟩ := by
      rw [endPhi_eq_lift]; simp [eval_shiftGen]
    have hLHS : NatCat.comp (rhoMor n) ⟨n, n, (symmInvEval n x).toPEquiv⟩ (by simp) =
        ⟨n + 1, n, (castSuccPEquiv n).symm.trans (symmInvEval n x).toPEquiv⟩ :=
      (NatCat.comp_congr (rhoMor_eq_mk n) rfl _ rfl).trans (comp_mk_mk _ _)
    have hRHS : NatCat.comp ⟨n + 1, n + 1, (liftCastSucc (symmInvEval n x)).toPEquiv⟩ (rhoMor n)
          (by simp) =
        ⟨n + 1, n, (liftCastSucc (symmInvEval n x)).toPEquiv.trans (castSuccPEquiv n).symm⟩ :=
      (NatCat.comp_congr rfl (rhoMor_eq_mk n) _ rfl).trans (comp_mk_mk _ _)
    refine (φ.map_comp _).trans <|
      (NatCat.comp_congr (endoLift_rho ..) ((endoLift_gen ..).trans hL) _ (by simp)).trans <|
      hLHS.trans (.trans ?_ ((φ.map_comp _).trans <|
        (NatCat.comp_congr ((endoLift_embedWord ..).trans hR) (endoLift_rho ..) _
          (by simp)).trans hRHS).symm)
    refine mk_ext_mem_iff fun a b ↦ ?_
    simp only [PEquiv.mem_trans, mem_castSuccPEquiv_symm_iff, mem_toPEquiv_liftCastSucc_iff]
    refine ⟨by rintro ⟨z, rfl, hzb⟩; exact ⟨Fin.castSucc b, .inl ⟨z, b, rfl, rfl, hzb⟩, rfl⟩, ?_⟩
    rintro ⟨_, ⟨i, j, ha, hj, hij⟩ | ⟨_, h⟩, rfl⟩
    · obtain rfl := Fin.castSucc_injective _ hj; exact ⟨i, ha.symm, hij⟩
    · exact absurd h (Fin.castSucc_ne_last b)

private lemma hwhisker_cap_comm (i k n : ℕ) (f : FreeTensorI) (hfd : NatCat.dom f = k)
    (hfc : NatCat.cod f = k) (hi : i + k ≤ n)
    {h₁ : NatCat.cod (tns (tns (ι i) f) (ι (n - k - i))) =
      NatCat.dom (tns (ι n) (.of SymmInvTensorGen.cap))}
    {h₂ : NatCat.cod (tns (ι n) (.of SymmInvTensorGen.cap)) =
      NatCat.dom (tns (tns (ι i) f) (ι (n + 1 - k - i)))} :
    NatCat.comp (tns (tns (ι i) f) (ι (n - k - i))) (tns (ι n) (.of SymmInvTensorGen.cap)) h₁ =
      NatCat.comp (tns (ι n) (.of SymmInvTensorGen.cap))
        (tns (tns (ι i) f) (ι (n + 1 - k - i))) h₂ := by
  have hcap : tns (ι n) (.of SymmInvTensorGen.cap) =
      tns (tns (ι i) (ι k)) (tns (ι (n - k - i)) (.of SymmInvTensorGen.cap)) := by
    dsimp only [tns, ι]
    rw [← StrictNatTensorCat.tensor_assoc, StrictNatTensorCat.idMor_tensor_idMor,
      StrictNatTensorCat.idMor_tensor_idMor, cast_idMor (by omega : i + k + (n - k - i) = n)]
  have hL : NatCat.comp (tns (tns (ι i) f) (ι (n - k - i))) (tns (ι n) (.of .cap)) h₁ =
      tns (tns (ι i) f) (tns (ι (n - k - i)) (.of .cap)) := by
    refine (NatCat.comp_congr rfl hcap _ (mkCompEq (by simp [hfc]))).trans ?_
    refine (StrictNatTensorCat.tensor_comp (mkCompEq (by simp [hfc]))
      (mkCompEq (by simp))).symm.trans ?_
    congr 1
    · dsimp only [tns, ι]; rw [← StrictNatTensorCat.tensor_comp (NatCat.cod_idMor i) hfc,
        comp_idMor_eq (ι i) (NatCat.cod_idMor i), comp_idMor_eq f hfc]
    · exact idMor_comp_eq (tns (ι (n - k - i)) (.of .cap)) (by simp)
  have hR : NatCat.comp (tns (ι n) (.of .cap)) (tns (tns (ι i) f) (ι (n + 1 - k - i))) h₂ =
      tns (tns (ι i) f) (tns (ι (n - k - i)) (.of .cap)) := by
    refine (NatCat.comp_congr hcap (congrArg (tns (tns (ι i) f))
      (cast_idMor (by omega : n + 1 - k - i = (n - k - i) + 1))) _
      (mkCompEq (by simp [hfd]))).trans ?_
    refine (StrictNatTensorCat.tensor_comp (mkCompEq (by simp [hfd]))
      (mkCompEq (by simp))).symm.trans ?_
    congr 1
    · dsimp only [tns, ι]; rw [← StrictNatTensorCat.tensor_comp (NatCat.cod_idMor i) hfd.symm,
        idMor_comp_eq (ι i) (NatCat.dom_idMor i), idMor_comp_eq f hfd]
    · exact comp_idMor_eq (tns (ι (n - k - i)) (.of .cap)) (by simp)
  exact hL.trans hR.symm

private lemma hcup_whisker_comm (i k n : ℕ) (f : FreeTensorI) (hfd : NatCat.dom f = k)
    (hfc : NatCat.cod f = k) (hi : i + k ≤ n)
    {h₁ : NatCat.cod (tns (ι n) (.of SymmInvTensorGen.cup)) =
      NatCat.dom (tns (tns (ι i) f) (ι (n - k - i)))}
    {h₂ : NatCat.cod (tns (tns (ι i) f) (ι (n + 1 - k - i))) =
      NatCat.dom (tns (ι n) (.of SymmInvTensorGen.cup))} :
    NatCat.comp (tns (ι n) (.of SymmInvTensorGen.cup)) (tns (tns (ι i) f) (ι (n - k - i))) h₁ =
      NatCat.comp (tns (tns (ι i) f) (ι (n + 1 - k - i)))
        (tns (ι n) (.of SymmInvTensorGen.cup)) h₂ := by
  have hcup : tns (ι n) (.of SymmInvTensorGen.cup) =
      tns (tns (ι i) (ι k)) (tns (ι (n - k - i)) (.of SymmInvTensorGen.cup)) := by
    dsimp only [tns, ι]
    rw [← StrictNatTensorCat.tensor_assoc, StrictNatTensorCat.idMor_tensor_idMor,
      StrictNatTensorCat.idMor_tensor_idMor, cast_idMor (by omega : i + k + (n - k - i) = n)]
  have hL : NatCat.comp (tns (ι n) (.of .cup)) (tns (tns (ι i) f) (ι (n - k - i))) h₁ =
      tns (tns (ι i) f) (tns (ι (n - k - i)) (.of .cup)) := by
    refine (NatCat.comp_congr hcup rfl _ (mkCompEq (by simp [hfd]))).trans ?_
    refine (StrictNatTensorCat.tensor_comp (mkCompEq (by simp [hfd]))
      (mkCompEq (by simp))).symm.trans ?_
    congr 1
    · dsimp only [tns, ι]; rw [← StrictNatTensorCat.tensor_comp (NatCat.cod_idMor i) hfd.symm,
        idMor_comp_eq (ι i) (NatCat.dom_idMor i), idMor_comp_eq f hfd]
    · exact comp_idMor_eq (tns (ι (n - k - i)) (.of .cup)) (by simp)
  have hR : NatCat.comp (tns (tns (ι i) f) (ι (n + 1 - k - i))) (tns (ι n) (.of .cup)) h₂ =
      tns (tns (ι i) f) (tns (ι (n - k - i)) (.of .cup)) := by
    refine (NatCat.comp_congr (congrArg (tns (tns (ι i) f))
      (cast_idMor (by omega : n + 1 - k - i = (n - k - i) + 1))) hcup _
      (mkCompEq (by simp [hfc]))).trans ?_
    refine (StrictNatTensorCat.tensor_comp (mkCompEq (by simp [hfc]))
      (mkCompEq (by simp))).symm.trans ?_
    congr 1
    · dsimp only [tns, ι]; rw [← StrictNatTensorCat.tensor_comp (NatCat.cod_idMor i) hfc,
        comp_idMor_eq (ι i) (NatCat.cod_idMor i), comp_idMor_eq f hfc]
    · exact idMor_comp_eq (tns (ι (n - k - i)) (.of .cup)) (by simp)
  exact hL.trans hR.symm

private lemma hA12_symmInv {u v : FreeNatCat (endoSrc (X := SymmInvGen)) endoTgt}
    (h : SymmInvEndoRel u v) :
    tensorConGen symmInvTensorRels (hatLift u) (hatLift v) := by
  have hlam (n : ℕ) : hatLift (endoLam n) = tns (ι n) (.of .cap) := by
    rw [hatLift, endoLam_def, FreeNatCat.lift_of]; rfl
  have hrho (n : ℕ) : hatLift (endoRho n) = tns (ι n) (.of .cup) := by
    rw [hatLift, endoRho_def, FreeNatCat.lift_of]; rfl
  have hgen (n : ℕ) (x : SymmInvGen n) :
      hatLift (endoGen n x) = hatEdge (.inr ⟨n, x⟩) := by
    rw [hatLift, endoGen_def, FreeNatCat.lift_of]
  cases h with
  | a5_lr n =>
    rw [hatLift.map_comp, hatLift.map_idMor,
      NatCat.comp_congr (hlam n) (hrho n) _ (mkCompEq (by simp))]
    have h1 : NatCat.comp (tns (ι n) (.of .cap)) (tns (ι n) (.of .cup)) (mkCompEq (by simp)) =
        tns (ι n) (NatCat.comp (.of .cap) (.of .cup) (mkCompEq rfl)) := by
      conv_rhs => lhs; rw [show ι n = NatCat.comp (ι n) (ι n) rfl from (NatCat.idMor_comp _).symm]
      exact (StrictNatTensorCat.tensor_comp (NatCat.cod_idMor n) (mkCompEq rfl)).symm
    rw [h1]
    refine tensorConGen.trans (tensorConGen.tensor_left (ι n)
      (tensorConGen.of (mem_symmInvTensorRels_iff.mpr .cap_cup))) ?_
    dsimp only [tns, ι]; rw [StrictNatTensorCat.idMor_tensor_idMor]; exact .refl _
  | a5_rl n =>
    rw [hatLift.map_comp, embedWord_of, hgen,
      NatCat.comp_congr (hrho n) (hlam n) _ (mkCompEq (by simp))]
    simp only [hatEdge, hatEGen, eCupCap, Fin.val_last]
    dsimp only [tns, ι]
    rw [cast_idMor (by omega : n + 1 - 1 - n = 0), StrictNatTensorCat.tensor_idMor_zero]
    conv_rhs => lhs; rw [show NatCat.idMor n = NatCat.comp (NatCat.idMor n) (NatCat.idMor n) rfl
      from (NatCat.idMor_comp _).symm]
    rw [StrictNatTensorCat.tensor_comp (NatCat.cod_idMor n) (mkCompEq rfl)]
    exact .refl _
  | a6 n hrel => exact hA12_symmInvRel hrel
  | a7_lam n x =>
    rw [hatLift.map_comp, hatLift.map_comp]
    rcases x with i | j
    · have hsh : hatLift (embedWord (n + 1) (shiftGen n (.inl i))) =
          hatEdge (.inr ⟨n + 1, .inl (Fin.castLE (by omega) i)⟩) := by
        rw [shiftGen, embedWord_of, hgen]
      rw [NatCat.comp_congr (hgen n (.inl i)) (hlam n) _
          (mkCompEq (by rw [← hgen]; simp)),
        NatCat.comp_congr (hlam n) hsh _
          (mkCompEq (by rw [← hsh, hatLift.map_dom]; simp))]
      simp only [hatEdge, hatSGen, Fin.val_castLE]
      rw [hwhisker_cap_comm i.1 2 n (.of .cross) rfl rfl (by omega)]; exact .refl _
    · have hsh : hatLift (embedWord (n + 1) (shiftGen n (.inr j))) =
          hatEdge (.inr ⟨n + 1, .inr (Fin.castSucc j)⟩) := by
        rw [shiftGen, embedWord_of, hgen]
      rw [NatCat.comp_congr (hgen n (.inr j)) (hlam n) _
          (mkCompEq (by rw [← hgen]; simp)),
        NatCat.comp_congr (hlam n) hsh _
          (mkCompEq (by rw [← hsh, hatLift.map_dom]; simp))]
      simp only [hatEdge, hatEGen, Fin.val_castSucc]
      rw [hwhisker_cap_comm j.1 1 n eCupCap dom_eCupCap cod_eCupCap (by omega)]; exact .refl _
  | a7_rho n x =>
    rw [hatLift.map_comp, hatLift.map_comp]
    rcases x with i | j
    · have hsh : hatLift (embedWord (n + 1) (shiftGen n (.inl i))) =
          hatEdge (.inr ⟨n + 1, .inl (Fin.castLE (by omega) i)⟩) := by
        rw [shiftGen, embedWord_of, hgen]
      rw [NatCat.comp_congr (hrho n) (hgen n (.inl i)) _
          (mkCompEq (by rw [← hgen]; simp)),
        NatCat.comp_congr hsh (hrho n) _
          (mkCompEq (by rw [← hsh, hatLift.map_cod]; simp))]
      simp only [hatEdge, hatSGen, Fin.val_castLE]
      rw [hcup_whisker_comm i.1 2 n (.of .cross) rfl rfl (by omega)]; exact .refl _
    · have hsh : hatLift (embedWord (n + 1) (shiftGen n (.inr j))) =
          hatEdge (.inr ⟨n + 1, .inr (Fin.castSucc j)⟩) := by
        rw [shiftGen, embedWord_of, hgen]
      rw [NatCat.comp_congr (hrho n) (hgen n (.inr j)) _
          (mkCompEq (by rw [← hgen]; simp)),
        NatCat.comp_congr hsh (hrho n) _
          (mkCompEq (by rw [← hsh, hatLift.map_cod]; simp))]
      simp only [hatEdge, hatEGen, Fin.val_castSucc]
      rw [hcup_whisker_comm j.1 1 n eCupCap dom_eCupCap cod_eCupCap (by omega)]; exact .refl _

/-- East's tensor presentation of the symmetric inverse category: $\mathcal{I}$ has strict tensor
presentation $\mathrm{TCat}\langle \Delta_{\mathcal{I}} : \Xi_{\mathcal{I}} \rangle$ via
`symmInvTensorHom`. -/
theorem hasTensorCatPresentation :
    HasTensorCatPresentation symmInvTensorSrc symmInvTensorTgt symmInvTensorRels
      symmInvTensorHom := by
  let Ω : Set (FreeNatCat (endoSrc (X := SymmInvGen)) endoTgt ×
      FreeNatCat (endoSrc (X := SymmInvGen)) endoTgt) := { p | SymmInvEndoRel p.1 p.2 }
  let w : ∀ n, FreeMonoid (SymmInvGen (n + 1)) := fun n ↦ .of (.inr (Fin.last n))
  have hA8 : ∀ n (u : FreeMonoid (SymmInvGen (n + 1))), ∃ v : FreeMonoid (SymmInvGen n),
      natCatConGen Ω (embedWord (n + 1) (w n * u * w n))
        (embedWord (n + 1) (w n * FreeMonoid.lift (shiftGen n) v * w n)) := by
    intro n u
    let β := FreeMonoid.lift (symmInvEval (n + 1)) u
    obtain ⟨v, hv⟩ := SymmetricInverseMonoid.surjective_lift_symmInvEval n
      (restrictCastSucc (SymmetricInverseMonoid.eGen (Fin.last n) * β *
        SymmetricInverseMonoid.eGen (Fin.last n)))
    refine ⟨v, ?_⟩
    have heval : FreeMonoid.lift (symmInvEval (n + 1)) (w n * u * w n) =
        FreeMonoid.lift (symmInvEval (n + 1)) (w n * FreeMonoid.lift (shiftGen n) v * w n) := by
      simp only [map_mul, w, FreeMonoid.lift_eval_of, symmInvEval_inr, eval_lift_shiftGen, hv]
      exact (eLast_mul_restrict_eq β).symm
    have hcon := (SymmetricInverseMonoid.lift_symmInvEval_eq_iff (n + 1) _ _).mp heval
    let c : Con (FreeMonoid (SymmInvGen (n + 1))) :=
      { r := fun a b ↦ natCatConGen Ω (embedWord (n + 1) a) (embedWord (n + 1) b)
        iseqv := ⟨fun _ ↦ .refl _, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
        mul' := fun {a₁ a₂ b₁ b₂} h₁ h₂ ↦ by
          rw [embedWord_mul, embedWord_mul]
          exact natCatConGen.trans (natCatConGen.comp_right (by simp) (by simp) h₁)
            (natCatConGen.comp_left (by simp) (by simp) h₂) }
    exact (Con.conGen_le (c := c)).2
      (fun a b hab ↦ natCatConGen.of (SymmInvEndoRel.a6 (n + 1) hab)) hcon
  exact hasTensorCatPresentation_of_endomorphism lamMor rhoMor dom_lamMor cod_lamMor
    dom_rhoMor cod_rhoMor lamMor_comp_rhoMor (fun n ↦ { p | symmInvRels n p.1 p.2 }) endPhi
    hA3_symmInv Ω (fun _ h ↦ hA4_symmInv h) w (fun n ↦ .a5_lr n) (fun n ↦ .a5_rl n)
    (fun n _ h ↦ .a6 n h) shiftGen (fun n x ↦ .a7_lam n x) (fun n x ↦ .a7_rho n x) hA8
    symmInvTensorRels_sound hatEdge hA10_symmInv hA11_symmInv (fun _ h ↦ hA12_symmInv h)

/-- Canonical strict tensor isomorphism between the tensor quotient presentation
$\mathrm{TCat}\langle \Delta_{\mathcal{I}} : \Xi_{\mathcal{I}} \rangle$ and
`SymmetricInverseCat`. -/
noncomputable def presentedEquiv :
    StrictNatTensorEquiv
      (StrictNatTensorQuotient (tensorConGen_isStrictNatTensorCon hasTensorCatPresentation.wf))
      SymmetricInverseCat :=
  hasTensorCatPresentation.quotientEquiv

/-- Surjectivity of `symmInvTensorHom` onto `SymmetricInverseCat`. -/
theorem surjective_symmInvTensorHom : Function.Surjective symmInvTensorHom :=
  hasTensorCatPresentation.1

/-- Kernel characterization of East's tensor presentation of `SymmetricInverseCat`. -/
theorem symmInvTensorHom_eq_iff
    (u v : FreeStrictTensorCat symmInvTensorSrc symmInvTensorTgt) :
    symmInvTensorHom u = symmInvTensorHom v ↔ tensorConGen symmInvTensorRels u v :=
  hasTensorCatPresentation.2 u v

/-- Non-tautology witness for the tensor presentation: the crossing generator `.cross` is not
tensor-congruent to `idMor 2`. -/
theorem not_tensorConGen_cross_idMor :
    ¬ tensorConGen symmInvTensorRels (.of .cross) (NatCat.idMor 2) := by
  intro h
  have heq := (symmInvTensorHom_eq_iff _ _).mpr h
  rw [symmInvTensorHom_of, symmInvTensorEval_cross, symmInvTensorHom.map_idMor] at heq
  exact swapMor_ne_idMor_two heq

end TensorPresentation
end SymmetricInverseCat
end PaperLib
