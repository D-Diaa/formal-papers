module

public import PaperLib.CategoryTheory.Linear.RelationEnvelope.Basic
public import Mathlib.LinearAlgebra.Projection

/-!
# Relational Transpose, Categorical Trace, and Subspace Intersection Nondegeneracy

This module equips `PaperLib.CategoryTheory.LinearRelationCat Fq k t` with its contravariant
relational transpose involution and categorical trace functional, proves the rank-nullity
intersection formula
`relTrace U (End.of (relHom P 1 ≫ relHom (relTranspose Q) 1)) = t ^ Module.finrank Fq (P ⊓ Q)`,
establishes the falling-factorial subspace identity
`t ^ Module.finrank Fq C = ∑ D ≤ C, ∏ i ∈ Finset.range (Module.finrank Fq D), (t - q ^ i)`,
and deduces nondegeneracy of the categorical trace pairing whenever
`∀ n : ℕ, t ≠ (Nat.card Fq : k) ^ n`.

## Main definitions

- `PaperLib.CategoryTheory.RelationEnvelope.relTranspose`:
  relational transpose `{(v, u) ∈ V × U | (u, v) ∈ P}` of a linear relation.
- `PaperLib.CategoryTheory.RelationEnvelope.transposeHom`,
  `PaperLib.CategoryTheory.RelationEnvelope.transposeEnd`:
  contravariant $k$-linear transpose maps on morphisms and endomorphisms in `LinearRelationCat`.
- `PaperLib.CategoryTheory.RelationEnvelope.relTrace`:
  categorical trace `End U →ₗ[k] k` sending `[P]` to `t ^ finrank Fq (P ⊓ Δ_U)`.

## Main results

- `PaperLib.CategoryTheory.RelationEnvelope.finite_submodule`:
  finiteness of the submodule lattice over any finite module.
- `PaperLib.CategoryTheory.RelationEnvelope.relTrace_comp_transpose_single`,
  `PaperLib.CategoryTheory.RelationEnvelope.relTrace_comp_comm`,
  `PaperLib.CategoryTheory.RelationEnvelope.relTrace_mul_comm`:
  rank-nullity trace–intersection formula and cyclic symmetry of `relTrace`.
- `PaperLib.CategoryTheory.RelationEnvelope.pow_finrank_eq_sum_prod_sub_card_pow`:
  falling-factorial subspace lattice decomposition of `t ^ finrank Fq C`.
- `PaperLib.CategoryTheory.RelationEnvelope.eq_zero_of_forall_sum_pow_finrank_inf_eq_zero`,
  `PaperLib.CategoryTheory.RelationEnvelope.relTrace_nondegenerate`:
  nondegeneracy of the intersection pairing and categorical trace at non-critical parameters.

## References

- F. Knop, *Tensor envelopes of regular categories*, Adv. Math. **214** (2007), no. 2, 571–617,
  DOI `10.1016/j.aim.2007.03.001`.
-/

public section

open scoped BigOperators
open CategoryTheory

namespace PaperLib.CategoryTheory.RelationEnvelope

section Transpose

variable {R U V W : Type*} [Semiring R]
  [AddCommMonoid U] [Module R U]
  [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module R W]

/-- The relational transpose `{(v, u) ∈ V × U | (u, v) ∈ P}` of a linear relation
`P : Submodule R (U × V)`. -/
@[expose]
def relTranspose (P : Submodule R (U × V)) : Submodule R (V × U) :=
  P.comap (LinearEquiv.prodComm R V U).toLinearMap

@[simp, grind =]
theorem mem_relTranspose {P : Submodule R (U × V)} {x : V × U} :
    x ∈ relTranspose P ↔ (x.2, x.1) ∈ P :=
  Iff.rfl

/-- Relational transposition is an involution. -/
@[simp]
theorem relTranspose_relTranspose (P : Submodule R (U × V)) :
    relTranspose (relTranspose P) = P := by
  ext ⟨u, v⟩
  rfl

/-- Relational transposition reverses relational composition. -/
@[simp]
theorem relComp_relTranspose (P : Submodule R (U × V)) (Q : Submodule R (V × W)) :
    relTranspose (P.relComp Q) = (relTranspose Q).relComp (relTranspose P) := by
  ext ⟨w, u⟩
  simp only [mem_relTranspose, Submodule.mem_relComp]
  exact ⟨fun ⟨v, hp, hq⟩ ↦ ⟨v, hq, hp⟩, fun ⟨v, hq, hp⟩ ↦ ⟨v, hp, hq⟩⟩

/-- Excess fiber kernels are preserved under reversing and transposing composable relations. -/
@[simp]
theorem relKernel_relTranspose (P : Submodule R (U × V)) (Q : Submodule R (V × W)) :
    PaperLib.Submodule.relKernel (relTranspose Q) (relTranspose P) =
      PaperLib.Submodule.relKernel P Q := by
  ext v
  simp only [PaperLib.Submodule.mem_relKernel, mem_relTranspose]
  exact and_comm

/-- Excess fiber dimension is preserved under reversing and transposing composable relations. -/
@[simp]
theorem relExcessDim_relTranspose (P : Submodule R (U × V)) (Q : Submodule R (V × W)) :
    PaperLib.Submodule.relExcessDim (relTranspose Q) (relTranspose P) =
      PaperLib.Submodule.relExcessDim P Q := by
  rw [PaperLib.Submodule.relExcessDim_def, PaperLib.Submodule.relExcessDim_def,
    relKernel_relTranspose]

@[simp]
theorem graph_id_relTranspose :
    relTranspose (LinearMap.id : U →ₗ[R] U).graph = (LinearMap.id : U →ₗ[R] U).graph := by
  ext ⟨u, v⟩
  simp [eq_comm]

end Transpose

section FallingFactorial

/-- Every submodule lattice over a finite module is finite. -/
theorem finite_submodule (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] [Finite M] :
    Finite (Submodule R M) :=
  Finite.of_injective (fun P : Submodule R M ↦ (· ∈ P)) fun _ _ h ↦
    Submodule.ext fun x ↦ iff_of_eq (congrFun h x)

variable {Fq : Type*} [Field Fq] [Finite Fq]

omit [Finite Fq] in
private theorem sum_complements_eq_card_pow
    {S : Type*} [AddCommGroup S] [Module Fq S] [FiniteDimensional Fq S]
    {e₀ : S} (he₀ : e₀ ≠ 0) :
    let L : Submodule Fq S := Submodule.span Fq {e₀}
    Nat.card { D : Submodule Fq S // ¬ L ≤ D ∧ D ⊔ L = ⊤ } =
      (Nat.card Fq) ^ (Module.finrank Fq S - 1) ∧
    ∀ D : { D : Submodule Fq S // ¬ L ≤ D ∧ D ⊔ L = ⊤ },
      Module.finrank Fq D.1 = Module.finrank Fq S - 1 := by
  classical
  intro L
  have hL_finrank : Module.finrank Fq L = 1 := finrank_span_singleton he₀
  obtain ⟨S₀, hS₀⟩ := Submodule.exists_isCompl L
  have hS₀_symm : IsCompl S₀ L := hS₀.symm
  have hdim_S : Module.finrank Fq S₀ + 1 = Module.finrank Fq S := by
    rw [← hL_finrank]
    exact Submodule.finrank_add_eq_of_isCompl hS₀_symm
  have hdim_S₀ : Module.finrank Fq S₀ = Module.finrank Fq S - 1 := by omega
  have hIsCompl_iff : ∀ D : Submodule Fq S, (¬ L ≤ D ∧ D ⊔ L = ⊤) ↔ IsCompl D L := by
    intro D
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨fun ⟨hnle, hsup⟩ ↦ ⟨?_, hsup⟩, fun ⟨hinf, hsup⟩ ↦ ⟨?_, hsup⟩⟩
    · rw [eq_bot_iff]
      intro x hx
      rcases Submodule.mem_span_singleton.mp hx.2 with ⟨c, rfl⟩
      by_cases hc : c = 0
      · simp [hc]
      · exfalso
        apply hnle
        rw [Submodule.span_singleton_le_iff_mem]
        simpa [inv_smul_smul₀ hc] using D.smul_mem c⁻¹ hx.1
    · intro hle
      have he_mem : e₀ ∈ D ⊓ L :=
        ⟨hle (Submodule.subset_span rfl), Submodule.subset_span rfl⟩
      rw [hinf] at he_mem
      exact he₀ ((Submodule.mem_bot Fq).mp he_mem)
  have hfinrank_D : ∀ D : Submodule Fq S, IsCompl D L →
      Module.finrank Fq D = Module.finrank Fq S - 1 := by
    intro D hDL
    have h := Submodule.finrank_add_eq_of_isCompl hDL
    rw [hL_finrank] at h
    omega
  let p₀ : S →ₗ[Fq] S₀ := S₀.projectionOnto L hS₀_symm
  let pL : S →ₗ[Fq] L := L.projectionOnto S₀ hS₀
  let toSub : (S₀ →ₗ[Fq] Fq) → { D : Submodule Fq S // ¬ L ≤ D ∧ D ⊔ L = ⊤ } := fun φ ↦
    ⟨LinearMap.range (S₀.subtype + φ.smulRight e₀), (hIsCompl_iff _).mpr <| by
      rw [isCompl_iff, disjoint_iff, codisjoint_iff]
      refine ⟨eq_bot_iff.mpr ?_, eq_top_iff.mpr ?_⟩
      · rintro y ⟨⟨x, rfl⟩, hyL⟩
        rcases Submodule.mem_span_singleton.mp hyL with ⟨c, hcy⟩
        simp only [LinearMap.add_apply, Submodule.coe_subtype, LinearMap.smulRight_apply] at hcy
        have hxL : (x : S) ∈ S₀ ⊓ L := by
          refine ⟨x.2, ?_⟩
          have hsub : (x : S) = (c - φ x) • e₀ := by
            calc
              (x : S) = ((x : S) + φ x • e₀) - φ x • e₀ := by abel
              _ = c • e₀ - φ x • e₀ := by rw [← hcy]
              _ = (c - φ x) • e₀ := (sub_smul c (φ x) e₀).symm
          rw [hsub]
          exact Submodule.mem_span_singleton.mpr ⟨c - φ x, rfl⟩
        rw [hS₀_symm.inf_eq_bot] at hxL
        have hx0 : x = 0 := Subtype.ext ((Submodule.mem_bot Fq).mp hxL)
        subst hx0
        simp
      · intro z _
        have hz : (p₀ z : S) + (pL z : S) = z :=
          Submodule.projection_add_projection_eq_self hS₀_symm z
        rcases Submodule.mem_span_singleton.mp (pL z).2 with ⟨c, hc⟩
        have hdecomp : z = (S₀.subtype + φ.smulRight e₀) (p₀ z) + (c - φ (p₀ z)) • e₀ := by
          simp only [LinearMap.add_apply, Submodule.coe_subtype, LinearMap.smulRight_apply,
            sub_smul]
          calc
            z = (p₀ z : S) + (pL z : S) := hz.symm
            _ = (p₀ z : S) + c • e₀ := by rw [← hc]
            _ = (p₀ z : S) + φ (p₀ z) • e₀ + (c • e₀ - φ (p₀ z) • e₀) := by abel
        rw [hdecomp]
        exact Submodule.add_mem_sup ⟨p₀ z, rfl⟩
          (Submodule.mem_span_singleton.mpr ⟨c - φ (p₀ z), rfl⟩)⟩
  have hbij : Function.Bijective toSub := by
    refine ⟨fun φ₁ φ₂ h ↦ ?_, fun ⟨D, hD⟩ ↦ ?_⟩
    · ext x
      have hmem : (x : S) + φ₁ x • e₀ ∈ (toSub φ₂).1 := by
        have hx₁ : (x : S) + φ₁ x • e₀ ∈ (toSub φ₁).1 := ⟨x, rfl⟩
        rwa [congrArg Subtype.val h] at hx₁
      rcases hmem with ⟨x', hx'⟩
      simp only [LinearMap.add_apply, Submodule.coe_subtype, LinearMap.smulRight_apply] at hx'
      have hdiff : ((x' - x : S₀) : S) = (φ₁ x - φ₂ x') • e₀ := by
        calc
          ((x' - x : S₀) : S) = ((x' : S) + φ₂ x' • e₀) - φ₂ x' • e₀ - (x : S) := by simp
          _ = ((x : S) + φ₁ x • e₀) - φ₂ x' • e₀ - (x : S) := by rw [hx']
          _ = (φ₁ x - φ₂ x') • e₀ := by rw [sub_smul]; abel
      have hx_eq : x' = x := by
        have hin : ((x' - x : S₀) : S) ∈ S₀ ⊓ L :=
          ⟨(x' - x).2, hdiff ▸ Submodule.mem_span_singleton.mpr ⟨_, rfl⟩⟩
        rw [hS₀_symm.inf_eq_bot] at hin
        exact sub_eq_zero.mp (Subtype.ext ((Submodule.mem_bot Fq).mp hin))
      subst hx_eq
      have hsmul : (φ₁ x' - φ₂ x') • e₀ = 0 := by simpa using hdiff.symm
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_right he₀)
    · have hDL : IsCompl D L := (hIsCompl_iff D).mp hD
      let qD : S →ₗ[Fq] D := D.projectionOnto L hDL
      let qL : S →ₗ[Fq] L := L.projectionOnto D hDL.symm
      let eL : L ≃ₗ[Fq] Fq := (LinearEquiv.toSpanNonzeroSingleton Fq S e₀ he₀).symm
      let φ : S₀ →ₗ[Fq] Fq := (-eL.toLinearMap).comp (qL.comp S₀.subtype)
      have hφ_mem : ∀ x : S₀, (x : S) + φ x • e₀ ∈ D := by
        intro x
        have hsum : (qD x : S) + (qL x : S) = (x : S) :=
          Submodule.projection_add_projection_eq_self hDL x
        have hqL : (eL (qL x)) • e₀ = (qL x : S) :=
          congrArg Subtype.val
            ((LinearEquiv.toSpanNonzeroSingleton Fq S e₀ he₀).apply_symm_apply (qL x))
        have hφx : φ x • e₀ = -(qL x : S) := by
          simp [φ, neg_smul, hqL]
        have hd : (x : S) + φ x • e₀ = (qD x : S) := by
          calc
            (x : S) + φ x • e₀ = ((qD x : S) + (qL x : S)) + -(qL x : S) := by rw [hsum, hφx]
            _ = (qD x : S) := by abel
        rw [hd]
        exact (qD x).2
      refine ⟨φ, Subtype.ext (le_antisymm ?_ ?_)⟩
      · rintro _ ⟨x, rfl⟩
        exact hφ_mem x
      · intro d hd
        have hsum : (p₀ d : S) + (pL d : S) = d :=
          Submodule.projection_add_projection_eq_self hS₀_symm d
        rcases Submodule.mem_span_singleton.mp (pL d).2 with ⟨c, hc⟩
        have hmemL : (c - φ (p₀ d)) • e₀ ∈ D ⊓ L := by
          refine ⟨?_, Submodule.mem_span_singleton.mpr ⟨_, rfl⟩⟩
          have heq : (c - φ (p₀ d)) • e₀ = d - ((p₀ d : S) + φ (p₀ d) • e₀) := by
            calc
              (c - φ (p₀ d)) • e₀ = (pL d : S) - φ (p₀ d) • e₀ := by rw [sub_smul, hc]
              _ = ((p₀ d : S) + (pL d : S)) - ((p₀ d : S) + φ (p₀ d) • e₀) := by abel
              _ = d - ((p₀ d : S) + φ (p₀ d) • e₀) := by rw [hsum]
          rw [heq]
          exact D.sub_mem hd (hφ_mem (p₀ d))
        rw [hDL.inf_eq_bot] at hmemL
        have hc_eq : c = φ (p₀ d) :=
          sub_eq_zero.mp ((smul_eq_zero.mp ((Submodule.mem_bot Fq).mp hmemL)).resolve_right he₀)
        exact ⟨p₀ d, by
          simp only [LinearMap.add_apply, Submodule.coe_subtype, LinearMap.smulRight_apply,
            ← hc_eq, hc, hsum]⟩
  have hcard_hom : Nat.card (S₀ →ₗ[Fq] Fq) = (Nat.card Fq) ^ Module.finrank Fq S₀ := by
    let b := Module.finBasis Fq S₀
    let eHom : (Fin (Module.finrank Fq S₀) → Fq) ≃ₗ[Fq] (S₀ →ₗ[Fq] Fq) := b.constr Fq
    rw [Nat.card_congr eHom.toEquiv.symm, Nat.card_fun, Nat.card_fin]
  refine ⟨?_, fun D ↦ hfinrank_D D.1 ((hIsCompl_iff D.1).mp D.2)⟩
  rw [← Nat.card_congr (Equiv.ofBijective toSub hbij), hcard_hom, hdim_S₀]

private theorem pow_finrank_self_eq_sum_prod
    {k : Type*} [CommRing k] (t : k) :
    ∀ (n : ℕ) (C : Type*) [AddCommGroup C] [Module Fq C] [FiniteDimensional Fq C]
      [Fintype (Submodule Fq C)],
      Module.finrank Fq C = n →
      t ^ n = ∑ D : Submodule Fq C,
        ∏ i ∈ Finset.range (Module.finrank Fq D), (t - (Nat.card Fq : k) ^ i)
  | 0, C, _, _, _, _, hn => by
    have htop : (⊥ : Submodule Fq C) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_bot, hn])
    let _ : Unique (Submodule Fq C) :=
      { default := ⊥
        uniq := fun D ↦ le_antisymm (le_top.trans_eq htop.symm) bot_le }
    rw [Fintype.sum_unique]
    have hbot : (default : Submodule Fq C) = ⊥ := rfl
    rw [hbot, finrank_bot, Finset.range_zero, Finset.prod_empty, pow_zero]
  | n + 1, C, _, _, _, _, hn => by
    classical
    have hpos : 0 < Module.finrank Fq C := by omega
    have hnt : Nontrivial C := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨e₀, he₀⟩ := exists_ne (0 : C)
    let L : Submodule Fq C := Submodule.span Fq {e₀}
    have hL_finrank : Module.finrank Fq L = 1 := finrank_span_singleton he₀
    have hquot_finrank : Module.finrank Fq (C ⧸ L) = n := by
      have h := Submodule.finrank_quotient_add_finrank L
      omega
    have : Finite (C ⧸ L) := Module.finite_of_finite Fq
    have : Finite (Submodule Fq (C ⧸ L)) := finite_submodule Fq (C ⧸ L)
    let _ : Fintype (Submodule Fq (C ⧸ L)) := Fintype.ofFinite _
    have ih := pow_finrank_self_eq_sum_prod t n (C ⧸ L) hquot_finrank
    let w : Submodule Fq C → k := fun D ↦
      ∏ i ∈ Finset.range (Module.finrank Fq D), (t - (Nat.card Fq : k) ^ i)
    let fiberMap : Submodule Fq C → Submodule Fq (C ⧸ L) := fun D ↦ (D ⊔ L).map L.mkQ
    rw [← Finset.sum_fiberwise_of_maps_to (g := fiberMap) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    have hfiber : ∀ Sbar : Submodule Fq (C ⧸ L),
        (∑ D ∈ Finset.univ.filter (fun D : Submodule Fq C ↦ fiberMap D = Sbar), w D) =
          t * ∏ i ∈ Finset.range (Module.finrank Fq Sbar), (t - (Nat.card Fq : k) ^ i) := by
      intro Sbar
      let S : Submodule Fq C := Sbar.comap L.mkQ
      have hLS : L ≤ S := by
        intro x hx
        simp [S, Submodule.mem_comap, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero L).mpr hx]
      have hSbar_eq : S.map L.mkQ = Sbar := Submodule.map_comap_eq_self (by
        rw [Submodule.range_mkQ]; exact le_top)
      have hS_dim : Module.finrank Fq S = Module.finrank Fq Sbar + 1 := by
        have h1 : Module.finrank Fq (S ⧸ L.comap S.subtype) +
            Module.finrank Fq (L.comap S.subtype) = Module.finrank Fq S :=
          Submodule.finrank_quotient_add_finrank _
        let eL' : L.comap S.subtype ≃ₗ[Fq] L :=
          { toFun := fun x ↦ ⟨x.1.1, x.2⟩
            invFun := fun y ↦ ⟨⟨y.1, hLS y.2⟩, y.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        let qMap : S →ₗ[Fq] Sbar := (L.mkQ.comp S.subtype).codRestrict Sbar fun x ↦ by
          rw [← hSbar_eq]; exact ⟨x.1, x.2, rfl⟩
        have hqSurj : Function.Surjective qMap := by
          rintro ⟨y, hy⟩
          rw [← hSbar_eq] at hy
          rcases hy with ⟨x, hxS, rfl⟩
          exact ⟨⟨x, hxS⟩, rfl⟩
        have hqKer : LinearMap.ker qMap = L.comap S.subtype := by
          ext ⟨x, hxS⟩
          simp [qMap, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        let eQuot : (S ⧸ L.comap S.subtype) ≃ₗ[Fq] Sbar :=
          (Submodule.quotEquivOfEq _ _ hqKer.symm).trans (qMap.quotKerEquivOfSurjective hqSurj)
        rw [eQuot.finrank_eq, eL'.finrank_eq, hL_finrank] at h1
        exact h1.symm
      have hfilt : Finset.univ.filter (fun D : Submodule Fq C ↦ fiberMap D = Sbar) =
          Finset.univ.filter (fun D : Submodule Fq C ↦ D ⊔ L = S) := by
        ext D
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, fiberMap]
        refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, hSbar_eq]⟩
        have hker : LinearMap.ker L.mkQ = L := Submodule.ker_mkQ L
        have h1 : ((D ⊔ L).map L.mkQ).comap L.mkQ = Sbar.comap L.mkQ :=
          congrArg (Submodule.comap L.mkQ) h
        rw [Submodule.comap_map_eq, hker, sup_assoc, sup_idem] at h1
        exact h1
      rw [hfilt]
      let T := Finset.univ.filter (fun D : Submodule Fq C ↦ D ⊔ L = S)
      rw [← Finset.sum_filter_add_sum_filter_not T (fun D ↦ L ≤ D)]
      have h_le : T.filter (fun D ↦ L ≤ D) = {S} := by
        ext D
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        refine ⟨fun ⟨hsup, hle⟩ ↦ by rwa [sup_eq_left.mpr hle] at hsup, fun h ↦ ?_⟩
        subst h
        exact ⟨sup_eq_left.mpr hLS, hLS⟩
      rw [h_le, Finset.sum_singleton]
      let e₀S : S := ⟨e₀, hLS (Submodule.subset_span rfl)⟩
      have he₀S : e₀S ≠ 0 := fun h ↦ he₀ (congrArg Subtype.val h)
      let LS : Submodule Fq S := Submodule.span Fq {e₀S}
      obtain ⟨hcard_comp, hdim_comp⟩ := sum_complements_eq_card_pow (Fq := Fq) he₀S
      have : Finite S := Module.finite_of_finite Fq
      have : Finite (Submodule Fq S) := finite_submodule Fq S
      let _ : Fintype { D' : Submodule Fq S // ¬ LS ≤ D' ∧ D' ⊔ LS = ⊤ } := Fintype.ofFinite _
      let embSub : { D' : Submodule Fq S // ¬ LS ≤ D' ∧ D' ⊔ LS = ⊤ } ≃
          { D : Submodule Fq C // D ∈ T.filter (fun D ↦ ¬ L ≤ D) } :=
        { toFun := fun ⟨D', hnle, hsup⟩ ↦ ⟨D'.map S.subtype, by
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
            have hLmap : LS.map S.subtype = L := by
              simp [LS, L, Submodule.map_span, Set.image_singleton, e₀S]
            refine ⟨?_, fun hLD ↦ hnle ?_⟩
            · calc
                D'.map S.subtype ⊔ L = D'.map S.subtype ⊔ LS.map S.subtype := by rw [hLmap]
                _ = (D' ⊔ LS).map S.subtype := (Submodule.map_sup D' LS S.subtype).symm
                _ = (⊤ : Submodule Fq S).map S.subtype := by rw [hsup]
                _ = S := by simp
            · intro x hx
              have hx' : (x : C) ∈ D'.map S.subtype :=
                hLD (hLmap ▸ Submodule.mem_map_of_mem hx)
              rcases hx' with ⟨y, hy, hyx⟩
              exact Subtype.ext hyx ▸ hy⟩
          invFun := fun ⟨D, hD⟩ ↦
            have hDT : D ⊔ L = S ∧ ¬ L ≤ D := by
              simpa [T, Finset.mem_filter] using hD
            ⟨D.comap S.subtype, ⟨fun hle ↦ hDT.2 ?_, eq_top_iff.mpr ?_⟩⟩
          left_inv := fun ⟨D', _, _⟩ ↦ Subtype.ext (Submodule.comap_map_eq_of_injective
            S.injective_subtype D')
          right_inv := fun ⟨D, hD⟩ ↦ by
            have hDT : D ⊔ L = S ∧ ¬ L ≤ D := by simpa [T, Finset.mem_filter] using hD
            have hDS : D ≤ S := le_sup_left.trans_eq hDT.1
            exact Subtype.ext (Submodule.map_comap_eq_self (by simpa using hDS)) }
      · have hcomp_sum : (T.filter (fun D ↦ ¬ L ≤ D)).sum w =
            ((Nat.card Fq : k) ^ Module.finrank Fq Sbar) *
              ∏ i ∈ Finset.range (Module.finrank Fq Sbar), (t - (Nat.card Fq : k) ^ i) := by
          rw [← Finset.sum_attach, ← Finset.univ_eq_attach, ← embSub.sum_comp]
          have hconst : ∀ x : { D' : Submodule Fq S // ¬ LS ≤ D' ∧ D' ⊔ LS = ⊤ },
              w (embSub x).1 =
                ∏ i ∈ Finset.range (Module.finrank Fq Sbar), (t - (Nat.card Fq : k) ^ i) := by
            intro x
            have hfx : Module.finrank Fq (embSub x).1 = Module.finrank Fq Sbar := by
              change Module.finrank Fq (x.1.map S.subtype) = _
              rw [(Submodule.equivMapOfInjective S.subtype S.injective_subtype x.1).symm.finrank_eq,
                hdim_comp x, hS_dim, Nat.add_sub_cancel]
            simp only [w, hfx]
          have hcard' : Fintype.card { D' : Submodule Fq S // ¬ LS ≤ D' ∧ D' ⊔ LS = ⊤ } =
              (Nat.card Fq) ^ Module.finrank Fq Sbar := by
            rw [← Nat.card_eq_fintype_card]
            change Nat.card { D' : Submodule Fq S //
              ¬ Submodule.span Fq {e₀S} ≤ D' ∧ D' ⊔ Submodule.span Fq {e₀S} = ⊤ } = _
            rw [hcard_comp, hS_dim, Nat.add_sub_cancel]
          calc
            (∑ x : { D' : Submodule Fq S // ¬ LS ≤ D' ∧ D' ⊔ LS = ⊤ }, w (embSub x).1)
                = ∑ _x : { D' : Submodule Fq S // ¬ LS ≤ D' ∧ D' ⊔ LS = ⊤ },
                    ∏ i ∈ Finset.range (Module.finrank Fq Sbar), (t - (Nat.card Fq : k) ^ i) :=
              Finset.sum_congr rfl fun x _ ↦ hconst x
            _ = ((Nat.card Fq : k) ^ Module.finrank Fq Sbar) *
                  ∏ i ∈ Finset.range (Module.finrank Fq Sbar), (t - (Nat.card Fq : k) ^ i) := by
              rw [Finset.sum_const, Finset.card_univ, hcard', nsmul_eq_mul, Nat.cast_pow]
        have hwS : w S = (t - (Nat.card Fq : k) ^ Module.finrank Fq Sbar) *
            ∏ i ∈ Finset.range (Module.finrank Fq Sbar), (t - (Nat.card Fq : k) ^ i) := by
          simp only [w, hS_dim, Finset.prod_range_succ, mul_comm]
        rw [hwS, hcomp_sum]
        ring
      · rw [Submodule.span_singleton_le_iff_mem]
        exact hle (Submodule.subset_span rfl)
      · rintro ⟨x, hxS⟩ _
        have hDS : D ≤ S := le_sup_left.trans_eq hDT.1
        have hxDL : x ∈ D ⊔ L := hDT.1.symm ▸ hxS
        rcases Submodule.mem_sup.mp hxDL with ⟨d, hd, l, hl, rfl⟩
        rcases Submodule.mem_span_singleton.mp hl with ⟨c, rfl⟩
        have heqS : (⟨d + c • e₀, hxS⟩ : S) = ⟨d, hDS hd⟩ + c • e₀S :=
          Subtype.ext rfl
        rw [heqS]
        exact Submodule.add_mem_sup hd (LS.smul_mem c (Submodule.subset_span rfl))
    rw [pow_succ', ih, Finset.mul_sum]
    exact Finset.sum_congr rfl fun Sbar _ ↦ (hfiber Sbar).symm

/-- **Subspace Falling-Factorial Decomposition**:
for any finite field `Fq`, finite-dimensional `Fq`-vector space `E`, commutative ring `k`,
`t : k`, and subspace `C : Submodule Fq E`,
`t ^ finrank Fq C = ∑ D ≤ C, ∏ i ∈ range (finrank Fq D), (t - |Fq| ^ i)`. -/
theorem pow_finrank_eq_sum_prod_sub_card_pow
    {E : Type*} [AddCommGroup E] [Module Fq E] [FiniteDimensional Fq E]
    [Fintype (Submodule Fq E)]
    {k : Type*} [CommRing k] (t : k) (C : Submodule Fq E)
    [DecidablePred (fun D : Submodule Fq E ↦ D ≤ C)] :
    t ^ Module.finrank Fq C =
      ∑ D ∈ Finset.univ.filter (fun D : Submodule Fq E ↦ D ≤ C),
        ∏ i ∈ Finset.range (Module.finrank Fq D), (t - (Nat.card Fq : k) ^ i) := by
  classical
  have : Finite C := Module.finite_of_finite Fq
  have : Finite (Submodule Fq C) := finite_submodule Fq C
  let _ : Fintype (Submodule Fq C) := Fintype.ofFinite _
  rw [pow_finrank_self_eq_sum_prod t (Module.finrank Fq C) C rfl]
  let e : Submodule Fq C ≃
      { D : Submodule Fq E // D ∈ Finset.univ.filter (fun D : Submodule Fq E ↦ D ≤ C) } :=
    { toFun := fun D' ↦ ⟨D'.map C.subtype, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rintro _ ⟨x, _, rfl⟩
        exact x.2⟩
      invFun := fun ⟨D, _⟩ ↦ D.comap C.subtype
      left_inv := fun D' ↦ Submodule.comap_map_eq_of_injective C.injective_subtype D'
      right_inv := fun ⟨D, hD⟩ ↦ by
        have hDC : D ≤ C := (Finset.mem_filter.mp hD).2
        exact Subtype.ext (Submodule.map_comap_eq_self (by simpa using hDC)) }
  rw [← Finset.sum_attach (Finset.univ.filter (fun D : Submodule Fq E ↦ D ≤ C)),
    ← Finset.univ_eq_attach, ← e.sum_comp]
  refine Finset.sum_congr rfl fun D' _ ↦ ?_
  have hdim : Module.finrank Fq (e D').1 = Module.finrank Fq D' :=
    (Submodule.equivMapOfInjective C.subtype C.injective_subtype D').symm.finrank_eq
  simp only [hdim]

/-- **Subspace Intersection Pairing Nondegeneracy**:
over a field `k` with `∀ n : ℕ, t ≠ (Nat.card Fq : k) ^ n`, the symmetric pairing
`(P, Q) ↦ t ^ finrank Fq ↥(P ⊓ Q)` on `Submodule Fq E` has zero radical. -/
theorem eq_zero_of_forall_sum_pow_finrank_inf_eq_zero
    {E : Type*} [AddCommGroup E] [Module Fq E] [FiniteDimensional Fq E]
    [Fintype (Submodule Fq E)]
    {k : Type*} [Field k] {t : k} (ht : ∀ n : ℕ, t ≠ (Nat.card Fq : k) ^ n)
    (c : Submodule Fq E → k)
    (hc : ∀ Q : Submodule Fq E,
      ∑ P : Submodule Fq E, c P * t ^ Module.finrank Fq ↥(P ⊓ Q) = 0) :
    c = 0 := by
  classical
  let w : Submodule Fq E → k := fun D ↦
    ∏ i ∈ Finset.range (Module.finrank Fq D), (t - (Nat.card Fq : k) ^ i)
  have hw_ne : ∀ D : Submodule Fq E, w D ≠ 0 := fun D ↦
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (ht i)
  let u : Submodule Fq E → k := fun D ↦
    ∑ P ∈ Finset.univ.filter (fun P : Submodule Fq E ↦ D ≤ P), c P
  have hu_sum : ∀ Q : Submodule Fq E,
      ∑ D ∈ Finset.univ.filter (fun D : Submodule Fq E ↦ D ≤ Q), w D * u D = 0 := by
    intro Q
    have hQ := hc Q
    have hrew : ∀ P : Submodule Fq E,
        t ^ Module.finrank Fq ↥(P ⊓ Q) =
          ∑ D ∈ Finset.univ.filter (fun D : Submodule Fq E ↦ D ≤ P ⊓ Q), w D :=
      fun P ↦ pow_finrank_eq_sum_prod_sub_card_pow t (P ⊓ Q)
    simp_rw [hrew, Finset.mul_sum] at hQ
    rw [← hQ]
    simp_rw [u, Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun ⟨D, P⟩ _ ↦ ⟨P, D⟩) ?_ ?_ ?_ ?_
    · rintro ⟨D, P⟩ hmem
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hmem ⊢
      exact le_inf hmem.2 hmem.1
    · rintro ⟨D₁, P₁⟩ _ ⟨D₂, P₂⟩ _ h
      cases h
      rfl
    · rintro ⟨P, D⟩ hmem
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and, le_inf_iff]
        at hmem
      exact ⟨⟨D, P⟩, by simp [hmem.1, hmem.2], rfl⟩
    · rintro ⟨D, P⟩ _
      exact mul_comm (w D) (c P)
  have hu_zero : ∀ n : ℕ, ∀ Q : Submodule Fq E, Module.finrank Fq Q = n → u Q = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro Q hQn
      have hQ := hu_sum Q
      rw [Finset.sum_eq_single Q] at hQ
      · exact (mul_eq_zero.mp hQ).resolve_left (hw_ne Q)
      · intro D hDQ hne
        have hle : D ≤ Q := (Finset.mem_filter.mp hDQ).2
        have hlt : Module.finrank Fq D < n := by
          rw [← hQn]
          exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne)
        rw [ih _ hlt D rfl, mul_zero]
      · intro hnot
        exact absurd (by simp : Q ∈ Finset.univ.filter (fun D : Submodule Fq E ↦ D ≤ Q)) hnot
  have hc_zero : ∀ m : ℕ, ∀ D : Submodule Fq E,
      Module.finrank Fq E - Module.finrank Fq D = m → c D = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro D hDm
      have hD : u D = 0 := hu_zero _ D rfl
      change ∑ P ∈ Finset.univ.filter (fun P : Submodule Fq E ↦ D ≤ P), c P = 0 at hD
      rw [Finset.sum_eq_single D] at hD
      · exact hD
      · intro P hDP hne
        have hle : D ≤ P := (Finset.mem_filter.mp hDP).2
        have hlt_dim : Module.finrank Fq D < Module.finrank Fq P :=
          Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne.symm)
        have hle_E : Module.finrank Fq P ≤ Module.finrank Fq E := Submodule.finrank_le P
        exact ih (Module.finrank Fq E - Module.finrank Fq P) (by omega) P rfl
      · intro hnot
        exact absurd (by simp : D ∈ Finset.univ.filter (fun P : Submodule Fq E ↦ D ≤ P)) hnot
  ext P
  exact hc_zero _ P rfl

end FallingFactorial

section TraceAndTranspose

universe u v

variable {Fq : Type u} [Field Fq] [Finite Fq] {k : Type v} [CommRing k] {t : k}

/-- Contravariant $k$-linear transpose map `(U ⟶ V) →ₗ[k] (V ⟶ U)` sending `[P]` to
`[relTranspose P]`. -/
noncomputable def transposeHom (U V : LinearRelationCat Fq k t) :
    (U ⟶ V) →ₗ[k] (V ⟶ U) :=
  Finsupp.lmapDomain k k relTranspose

@[simp]
theorem transposeHom_single (U V : LinearRelationCat Fq k t)
    (P : Submodule Fq (U × V)) (a : k) :
    transposeHom U V (Finsupp.single P a : U ⟶ V) =
      (Finsupp.single (relTranspose P) a : V ⟶ U) :=
  Finsupp.mapDomain_single

/-- Contravariance of `transposeHom` with respect to composition in `LinearRelationCat Fq k t`. -/
theorem transposeHom_comp {U V W : LinearRelationCat Fq k t} (f : U ⟶ V) (g : V ⟶ W) :
    transposeHom U W (f ≫ g) = transposeHom V W g ≫ transposeHom U V f := by
  let L : (Submodule Fq (U × V) →₀ k) →ₗ[k] (Submodule Fq (V × W) →₀ k) →ₗ[k] (W ⟶ U) :=
    { toFun := fun f' ↦ (transposeHom U W).comp (LinearRelationCat.compBilin U V W f')
      map_add' := fun f₁ f₂ ↦ by apply LinearMap.ext; intro g'; simp [map_add]
      map_smul' := fun c f₁ ↦ by apply LinearMap.ext; intro g'; simp [map_smul] }
  let R : (Submodule Fq (U × V) →₀ k) →ₗ[k] (Submodule Fq (V × W) →₀ k) →ₗ[k] (W ⟶ U) :=
    { toFun := fun f' ↦
        { toFun := fun g' ↦
            LinearRelationCat.compBilin W V U (transposeHom V W g') (transposeHom U V f')
          map_add' := fun _ _ ↦ by simp [map_add]
          map_smul' := fun _ _ ↦ by simp [map_smul] }
      map_add' := fun f₁ f₂ ↦ by apply LinearMap.ext; intro g'; simp [map_add]
      map_smul' := fun c f₁ ↦ by apply LinearMap.ext; intro g'; simp [map_smul] }
  have hLR : L = R := by
    refine Finsupp.lhom_ext' fun P ↦ LinearMap.ext_ring ?_
    refine Finsupp.lhom_ext' fun Q ↦ LinearMap.ext_ring ?_
    change transposeHom U W
        (LinearRelationCat.compBilin U V W (Finsupp.single P 1) (Finsupp.single Q 1)) =
      LinearRelationCat.compBilin W V U
        (transposeHom V W (Finsupp.single Q (1 : k) : V ⟶ W))
        (transposeHom U V (Finsupp.single P (1 : k) : U ⟶ V))
    rw [LinearRelationCat.compBilin_single, transposeHom_single, transposeHom_single,
      transposeHom_single, LinearRelationCat.compBilin_single]
    simp
  exact congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe hLR) f)) g

/-- Endomorphism $k$-linear transpose map `End U →ₗ[k] End U`. -/
noncomputable def transposeEnd (U : LinearRelationCat Fq k t) :
    End U →ₗ[k] End U :=
  (End.linearEquiv (R := k) (X := U)).symm.toLinearMap.comp
    ((transposeHom U U).comp (End.linearEquiv (R := k) (X := U)).toLinearMap)

/-- Categorical trace `End U →ₗ[k] k` on `LinearRelationCat Fq k t`, sending a basis endomorphism
`[P]` (`P ≤ U × U`) to `t ^ finrank Fq ↥(P ⊓ Δ_U)`. -/
noncomputable def relTrace (U : LinearRelationCat Fq k t) :
    End U →ₗ[k] k :=
  (Finsupp.lsum k fun P : Submodule Fq (U × U) ↦
    LinearMap.toSpanSingleton k k
      (t ^ Module.finrank Fq ↥(P ⊓ (LinearMap.id : U →ₗ[Fq] U).graph))).comp
    (End.linearEquiv (R := k) (X := U)).toLinearMap

@[simp]
theorem relTrace_single (U : LinearRelationCat Fq k t) (P : Submodule Fq (U × U)) (a : k) :
    relTrace U (End.of (Finsupp.single P a : U ⟶ U)) =
      a * t ^ Module.finrank Fq ↥(P ⊓ (LinearMap.id : U →ₗ[Fq] U).graph) := by
  change (Finsupp.lsum k fun Q : Submodule Fq (U × U) ↦
    LinearMap.toSpanSingleton k k
      (t ^ Module.finrank Fq ↥(Q ⊓ (LinearMap.id : U →ₗ[Fq] U).graph)))
    (Finsupp.single P a) = _
  simp

/-- **Trace–Intersection Formula**:
for any `P, Q : Submodule Fq (U × V)`, the categorical trace of `[P] ≫ [relTranspose Q]` equals
`t ^ finrank Fq ↥(P ⊓ Q)`. -/
theorem relTrace_comp_transpose_single {U V : LinearRelationCat Fq k t}
    (P Q : Submodule Fq (U × V)) :
    relTrace U (End.of ((Finsupp.single P (1 : k) : U ⟶ V) ≫
        (Finsupp.single (relTranspose Q) (1 : k) : V ⟶ U))) =
      t ^ Module.finrank Fq ↥(P ⊓ Q) := by
  rw [LinearRelationCat.single_comp_single, one_mul, one_mul, relTrace_single, ← pow_add]
  congr 1
  let π₁ : (P ⊓ Q : Submodule Fq (U × V)) →ₗ[Fq] U :=
    (LinearMap.fst Fq U V).comp (P ⊓ Q).subtype
  have h := LinearMap.finrank_range_add_finrank_ker π₁
  let eKer : LinearMap.ker π₁ ≃ₗ[Fq] PaperLib.Submodule.relKernel P (relTranspose Q) :=
    { toFun := fun ⟨⟨⟨u, v⟩, hPQ⟩, hu⟩ ↦ ⟨v, by
        have hu0 : u = 0 := hu
        subst hu0
        exact ⟨hPQ.1, hPQ.2⟩⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨⟨(0, v), ⟨hv.1, hv.2⟩⟩, rfl⟩
      left_inv := fun ⟨⟨⟨u, v⟩, _⟩, hu⟩ ↦ by
        have hu0 : u = 0 := hu
        subst hu0
        rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eRan : LinearMap.range π₁ ≃ₗ[Fq]
      ((P.relComp (relTranspose Q)) ⊓ (LinearMap.id : U →ₗ[Fq] U).graph : Submodule Fq (U × U)) :=
    { toFun := fun ⟨u, hu⟩ ↦ ⟨(u, u), ⟨by
        rcases hu with ⟨⟨⟨u', v⟩, hP, hQ⟩, rfl⟩
        exact Submodule.mem_relComp.mpr ⟨v, hP, hQ⟩, rfl⟩⟩
      invFun := fun ⟨⟨u₁, u₂⟩, hcomp, hid⟩ ↦ ⟨u₁, by
        have heq : u₂ = u₁ := hid
        rw [heq] at hcomp
        rcases Submodule.mem_relComp.mp hcomp with ⟨v, hP, hQ⟩
        exact ⟨⟨(u₁, v), hP, hQ⟩, rfl⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨u₁, u₂⟩, _, hid⟩ ↦ by
        have heq : u₂ = u₁ := hid
        subst heq
        rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [eKer.finrank_eq, eRan.finrank_eq, ← PaperLib.Submodule.relExcessDim_def] at h
  omega

/-- Cyclic symmetry of `relTrace`: `relTrace U (f ≫ g) = relTrace V (g ≫ f)` for all `f : U ⟶ V`
and `g : V ⟶ U`. -/
theorem relTrace_comp_comm {U V : LinearRelationCat Fq k t} (f : U ⟶ V) (g : V ⟶ U) :
    relTrace U (End.of (f ≫ g)) = relTrace V (End.of (g ≫ f)) := by
  let L : (Submodule Fq (U × V) →₀ k) →ₗ[k] (Submodule Fq (V × U) →₀ k) →ₗ[k] k :=
    { toFun := fun f' ↦
        { toFun := fun g' ↦ relTrace U (End.of (LinearRelationCat.compBilin U V U f' g'))
          map_add' := fun g₁ g₂ ↦ by
            rw [map_add]; exact map_add (relTrace U) _ _
          map_smul' := fun c g₁ ↦ by
            rw [map_smul]; exact map_smul (relTrace U) c _ }
      map_add' := fun f₁ f₂ ↦ by
        apply LinearMap.ext; intro g'
        change relTrace U (End.of (LinearRelationCat.compBilin U V U (f₁ + f₂) g')) = _
        rw [map_add, LinearMap.add_apply]
        exact map_add (relTrace U) _ _
      map_smul' := fun c f₁ ↦ by
        apply LinearMap.ext; intro g'
        change relTrace U (End.of (LinearRelationCat.compBilin U V U (c • f₁) g')) = _
        rw [map_smul, LinearMap.smul_apply]
        exact map_smul (relTrace U) c _ }
  let R : (Submodule Fq (U × V) →₀ k) →ₗ[k] (Submodule Fq (V × U) →₀ k) →ₗ[k] k :=
    { toFun := fun f' ↦
        { toFun := fun g' ↦ relTrace V (End.of (LinearRelationCat.compBilin V U V g' f'))
          map_add' := fun g₁ g₂ ↦ by
            rw [map_add, LinearMap.add_apply]; exact map_add (relTrace V) _ _
          map_smul' := fun c g₁ ↦ by
            rw [map_smul, LinearMap.smul_apply]; exact map_smul (relTrace V) c _ }
      map_add' := fun f₁ f₂ ↦ by
        apply LinearMap.ext; intro g'
        change relTrace V (End.of (LinearRelationCat.compBilin V U V g' (f₁ + f₂))) = _
        rw [map_add]
        exact map_add (relTrace V) _ _
      map_smul' := fun c f₁ ↦ by
        apply LinearMap.ext; intro g'
        change relTrace V (End.of (LinearRelationCat.compBilin V U V g' (c • f₁))) = _
        rw [map_smul]
        exact map_smul (relTrace V) c _ }
  have hLR : L = R := by
    refine Finsupp.lhom_ext' fun P ↦ LinearMap.ext_ring ?_
    refine Finsupp.lhom_ext' fun Q ↦ LinearMap.ext_ring ?_
    change relTrace U (End.of ((Finsupp.single P (1 : k) : U ⟶ V) ≫
        (Finsupp.single Q (1 : k) : V ⟶ U))) =
      relTrace V (End.of ((Finsupp.single Q (1 : k) : V ⟶ U) ≫
        (Finsupp.single P (1 : k) : U ⟶ V)))
    have hQ : Q = relTranspose (relTranspose Q) := (relTranspose_relTranspose Q).symm
    have hP : P = relTranspose (relTranspose P) := (relTranspose_relTranspose P).symm
    conv_lhs => rw [hQ]
    conv_rhs => rw [hP]
    rw [relTrace_comp_transpose_single, relTrace_comp_transpose_single]
    let eSwap : (P ⊓ relTranspose Q : Submodule Fq (U × V)) ≃ₗ[Fq]
        (Q ⊓ relTranspose P : Submodule Fq (V × U)) :=
      { toFun := fun ⟨⟨u, v⟩, hP', hQ'⟩ ↦ ⟨(v, u), hQ', hP'⟩
        invFun := fun ⟨⟨v, u⟩, hQ', hP'⟩ ↦ ⟨(u, v), hP', hQ'⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [eSwap.finrank_eq]
  exact congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe hLR) f)) g

/-- Symmetry of `relTrace` on endomorphism products: `relTrace U (a * b) = relTrace U (b * a)`. -/
theorem relTrace_mul_comm (U : LinearRelationCat Fq k t) (a b : End U) :
    relTrace U (a * b) = relTrace U (b * a) :=
  relTrace_comp_comm b.asHom a.asHom

/-- **Nondegeneracy of `relTrace` at Non-Critical Parameters**:
over a field `K` with `∀ n : ℕ, t ≠ (Nat.card Fq : K) ^ n`, if `x : End U` satisfies
`relTrace U (y * x) = 0` for every `y : End U`, then `x = 0`. -/
theorem relTrace_nondegenerate {K : Type v} [Field K] {t : K}
    (ht : ∀ n : ℕ, t ≠ (Nat.card Fq : K) ^ n)
    (U : LinearRelationCat Fq K t) (x : End U)
    (hx : ∀ y : End U, relTrace U (y * x) = 0) :
    x = 0 := by
  classical
  have : Finite U := Module.finite_of_finite Fq
  have : Finite (Submodule Fq (U × U)) := finite_submodule Fq (U × U)
  let _ : Fintype (Submodule Fq (U × U)) := Fintype.ofFinite _
  let xF : Submodule Fq (U × U) →₀ K := x.asHom
  let c : Submodule Fq (U × U) → K := fun P ↦ xF P
  have hc : c = 0 := by
    refine eq_zero_of_forall_sum_pow_finrank_inf_eq_zero ht c fun Q ↦ ?_
    have hQ : relTrace U (End.of (Finsupp.single (relTranspose Q) (1 : K) : U ⟶ U) * x) = 0 :=
      hx _
    let mulQ : (Submodule Fq (U × U) →₀ K) →ₗ[K] End U :=
      { toFun := fun f ↦
          End.of ((f : U ⟶ U) ≫ (Finsupp.single (relTranspose Q) (1 : K) : U ⟶ U))
        map_add' := fun f₁ f₂ ↦ by
          ext1; exact Preadditive.add_comp U U U (f₁ : U ⟶ U) (f₂ : U ⟶ U) _
        map_smul' := fun r f₁ ↦ by
          ext1; exact Linear.smul_comp U U U r (f₁ : U ⟶ U) _ }
    let φQ : (Submodule Fq (U × U) →₀ K) →ₗ[K] K := (relTrace U).comp mulQ
    have hφ_single : ∀ P : Submodule Fq (U × U), ∀ r : K,
        φQ (Finsupp.single P r) = r * t ^ Module.finrank Fq ↥(P ⊓ Q) := by
      intro P r
      have hsmul : (Finsupp.single P r : Submodule Fq (U × U) →₀ K) =
          r • Finsupp.single P (1 : K) := by
        simp [Finsupp.smul_single]
      rw [hsmul, map_smul, smul_eq_mul]
      congr 1
      exact relTrace_comp_transpose_single P Q
    have hsum_supp : φQ xF =
        ∑ P ∈ xF.support, xF P * t ^ Module.finrank Fq ↥(P ⊓ Q) := by
      conv_lhs => rw [← Finsupp.sum_single xF]
      rw [Finsupp.sum, map_sum]
      exact Finset.sum_congr rfl fun P _ ↦ hφ_single P (xF P)
    have hfull : ∑ P : Submodule Fq (U × U), c P * t ^ Module.finrank Fq ↥(P ⊓ Q) =
        ∑ P ∈ xF.support, xF P * t ^ Module.finrank Fq ↥(P ⊓ Q) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun P _ hP ↦ ?_
      rw [Finsupp.notMem_support_iff.mp hP, zero_mul]
    rw [hfull, ← hsum_supp]
    exact hQ
  apply End.ext
  change (xF : Submodule Fq (U × U) →₀ K) = 0
  ext P
  exact congrFun hc P

end TraceAndTranspose

end PaperLib.CategoryTheory.RelationEnvelope
