module

public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.GroupTheory.GroupAlgGeom.EquationallyNoetherian

import Mathlib.GroupTheory.SemidirectProduct
import TauCeti.GroupTheory.GroupAlgGeom.Linear

/-!
# Product and Finite-Index Permanence of Equational Noetherianity

This module establishes permanence properties of equationally Noetherian groups
(`TauCeti.GroupAlgGeom.IsEquationallyNoetherian`) under direct products, subdirect embeddings,
and finite-index group extensions:

1. **Direct and subdirect products**: Evaluation and solution loci `V` over binary direct products
   `ι₁.prod ι₂ : G →* H₁ × H₂` and indexed direct products `MonoidHom.pi ι : G →* ∀ i, H i` factor
   coordinatewise (`eval_prod_apply`, `mem_V_prod_iff`, `V_prod`, `eval_pi_apply`, `mem_V_pi_iff`,
   `V_pi`), yielding radical intersection identities (`Rad_prod_eq_inf`, `Rad_pi_eq_iInf`) and
   permanence of `IsEquationallyNoetherian` under binary products (`IsEquationallyNoetherian.prod`),
   finite indexed products (`IsEquationallyNoetherian.pi`), finite subdirect products
   (`IsEquationallyNoetherian.of_injective_pi`), and arbitrary Cartesian powers with diagonal
   coefficients (`IsEquationallyNoetherian.pi_const`).
2. **Baumslag–Myasnikov–Roman'kov finite-index ascent**: If a group `H` possesses a subgroup
   `K ≤ H` of finite index that is equationally Noetherian over itself (`IsEquationallyNoetherian
   (.id K)`), then `H` is equationally Noetherian over itself (`IsEquationallyNoetherian
   .of_finiteIndex_id`) and consequently over every coefficient homomorphism `ι : G →* H`
   (`IsEquationallyNoetherian.of_finiteIndex`, `isEquationallyNoetherian_of_injective_finiteIndex`).
   Passing to the normal core `M = K.normalCore`, the proof partitions `H^X` into the finitely many
   coset fibers of `H ⧸ M` and encodes evaluation on each fiber via a Schreier cocycle action
   `H →* MulAut (GX M (X × (H ⧸ M)))` and its semidirect product (`IsEquationallyNoetherian
   .of_normal_finiteIndex`).
3. **Virtually abelian, virtually linear, and virtually free groups**: Every group admitting a
   finite-index commutative subgroup (`isEquationallyNoetherian_of_finiteIndex_comm`), a
   finite-index subgroup linear over a commutative Noetherian ring
   (`isEquationallyNoetherian_of_finiteIndex_generalLinearGroup`), or a finite-index subgroup with
   a free basis (`isEquationallyNoetherian_of_finiteIndex_freeGroupBasis`,
   `isEquationallyNoetherian_of_finiteIndex_freeGroup`) is equationally Noetherian over arbitrary
   coefficients; in particular so is every dihedral group `DihedralGroup n`
   (`isEquationallyNoetherian_dihedralGroup`).
4. **Sharpness and `[Nontrivial]` witnesses**: The infinite dihedral group `DihedralGroup 0` is
   infinite, nonabelian, and equationally Noetherian over itself, whereas any infinite Cartesian
   power `κ → DihedralGroup 0` fails to be equationally Noetherian over itself
   (`not_isEquationallyNoetherian_pi_dihedralGroup_zero`), showing that `[Finite I]` cannot be
   omitted in `IsEquationallyNoetherian.pi`.

## Main declarations

- `PaperLib.GroupAlgGeom.eval_prod_apply`, `PaperLib.GroupAlgGeom.mem_V_prod_iff`,
  `PaperLib.GroupAlgGeom.V_prod`, `PaperLib.GroupAlgGeom.nonempty_V_prod_iff`,
  `PaperLib.GroupAlgGeom.inf_Rad_le_Rad_prod`, `PaperLib.GroupAlgGeom.Rad_prod_eq_inf`:
  coordinatewise evaluation, algebraic sets, and radicals over `H₁ × H₂`.
- `PaperLib.GroupAlgGeom.eval_pi_apply`, `PaperLib.GroupAlgGeom.mem_V_pi_iff`,
  `PaperLib.GroupAlgGeom.V_pi`, `PaperLib.GroupAlgGeom.nonempty_V_pi_iff`,
  `PaperLib.GroupAlgGeom.iInf_Rad_le_Rad_pi`, `PaperLib.GroupAlgGeom.Rad_pi_eq_iInf`:
  coordinatewise evaluation, algebraic sets, and radicals over `∀ i, H i`.
- `PaperLib.GroupAlgGeom.IsEquationallyNoetherian.prod`,
  `PaperLib.GroupAlgGeom.IsEquationallyNoetherian.of_injective_prod`,
  `PaperLib.GroupAlgGeom.IsEquationallyNoetherian.pi`,
  `PaperLib.GroupAlgGeom.IsEquationallyNoetherian.of_injective_pi`,
  `PaperLib.GroupAlgGeom.IsEquationallyNoetherian.pi_const`,
  `PaperLib.GroupAlgGeom.IsEquationallyNoetherian.of_injective_pi_const`:
  product, subdirect-product, and diagonal Cartesian-power permanence of equational Noetherianity.
- `PaperLib.GroupAlgGeom.IsEquationallyNoetherian.of_normal_finiteIndex`,
  `PaperLib.GroupAlgGeom.IsEquationallyNoetherian.of_finiteIndex_id`,
  `PaperLib.GroupAlgGeom.IsEquationallyNoetherian.of_finiteIndex`,
  `PaperLib.GroupAlgGeom.isEquationallyNoetherian_of_injective_finiteIndex`:
  the Baumslag–Myasnikov–Roman'kov finite-index ascent theorem.
- `PaperLib.GroupAlgGeom.isEquationallyNoetherian_of_finiteIndex_comm`,
  `PaperLib.GroupAlgGeom.isEquationallyNoetherian_of_finiteIndex_generalLinearGroup`,
  `PaperLib.GroupAlgGeom.isEquationallyNoetherian_of_finiteIndex_freeGroupBasis`,
  `PaperLib.GroupAlgGeom.isEquationallyNoetherian_of_finiteIndex_freeGroup`,
  `PaperLib.GroupAlgGeom.isEquationallyNoetherian_dihedralGroup`:
  equational Noetherianity of virtually abelian, virtually linear, virtually free, and dihedral
  groups.
- `PaperLib.GroupAlgGeom.not_isEquationallyNoetherian_pi_dihedralGroup_zero`:
  infinite-product non-Noetherianity counterexample over `DihedralGroup 0`.

## References

* G. Baumslag, A. Myasnikov, and V. Roman'kov, *Two Theorems about Equationally Noetherian
  Groups*, J. Algebra (1997), `doi:10.1006/jabr.1997.7025`.
* G. Baumslag, A. Myasnikov, and V. Remeslennikov, *Algebraic Geometry over Groups I. Algebraic
  Sets and Ideal Theory*, J. Algebra (1999), `doi:10.1006/jabr.1999.7881`.
* R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Springer-Verlag (1977),
  ISBN 3-540-07642-5.
* D. J. S. Robinson, *A Course in the Theory of Groups*, Springer-Verlag (1982),
  `doi:10.1007/978-1-4684-0128-8`.
-/

public section

namespace PaperLib.GroupAlgGeom

open TauCeti.GroupAlgGeom Monoid.Coprod

/-! ### Direct products, indexed products, and subdirect permanence -/

section Prod

variable {G H₁ H₂ K X : Type*} [Group G] [Group H₁] [Group H₂] [Group K]

/-- Evaluating a word `w ∈ G[X]` in a binary direct product `H₁ × H₂` with product coefficients
`ι₁.prod ι₂` evaluates coordinatewise along `Prod.fst` and `Prod.snd`. -/
@[scoped simp, scoped grind =]
theorem eval_prod_apply (ι₁ : G →* H₁) (ι₂ : G →* H₂) (v : X → H₁ × H₂) (w : GX G X) :
    eval (ι₁.prod ι₂) v w = (eval ι₁ (Prod.fst ∘ v) w, eval ι₂ (Prod.snd ∘ v) w) := by
  refine Prod.ext ?_ ?_
  · have h₁ := DFunLike.congr_fun ((MonoidHom.fst H₁ H₂).comp_eval (ι := ι₁.prod ι₂) (v := v)) w
    simpa only [MonoidHom.comp_apply, MonoidHom.coe_fst, MonoidHom.fst_comp_prod] using h₁
  · have h₂ := DFunLike.congr_fun ((MonoidHom.snd H₁ H₂).comp_eval (ι := ι₁.prod ι₂) (v := v)) w
    simpa only [MonoidHom.comp_apply, MonoidHom.coe_snd, MonoidHom.snd_comp_prod] using h₂

/-- A tuple `v : X → H₁ × H₂` solves `S ⊆ G[X]` over `ι₁.prod ι₂` if and only if its two
coordinate projections solve `S` over `ι₁` and `ι₂`, respectively. -/
theorem mem_V_prod_iff {ι₁ : G →* H₁} {ι₂ : G →* H₂} {S : Set (GX G X)} {v : X → H₁ × H₂} :
    v ∈ V (ι₁.prod ι₂) S ↔ (Prod.fst ∘ v) ∈ V ι₁ S ∧ (Prod.snd ∘ v) ∈ V ι₂ S := by
  rw [mem_V, mem_V, mem_V]
  refine ⟨fun h ↦ ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩, fun ⟨h₁, h₂⟩ s hs ↦ ?_⟩
  · exact (Prod.mk_eq_one.1 (eval_prod_apply ι₁ ι₂ v s ▸ h s hs)).1
  · exact (Prod.mk_eq_one.1 (eval_prod_apply ι₁ ι₂ v s ▸ h s hs)).2
  · rw [eval_prod_apply, h₁ s hs, h₂ s hs, Prod.mk_eq_one]
    exact ⟨rfl, rfl⟩

/-- The algebraic set of `S ⊆ G[X]` in `H₁ × H₂` is the intersection of the preimages of `V ι₁ S`
and `V ι₂ S` under coordinatewise projection. -/
theorem V_prod (ι₁ : G →* H₁) (ι₂ : G →* H₂) (S : Set (GX G X)) :
    V (ι₁.prod ι₂) S = ((Prod.fst ∘ ·) ⁻¹' V ι₁ S) ∩ ((Prod.snd ∘ ·) ⁻¹' V ι₂ S) := by
  ext v
  exact mem_V_prod_iff

/-- A system `S ⊆ G[X]` has a solution in `H₁ × H₂` if and only if it has solutions in both `H₁`
and `H₂`. -/
theorem nonempty_V_prod_iff {ι₁ : G →* H₁} {ι₂ : G →* H₂} {S : Set (GX G X)} :
    (V (ι₁.prod ι₂) S).Nonempty ↔ (V ι₁ S).Nonempty ∧ (V ι₂ S).Nonempty := by
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩ ↦ ?_⟩
  · rw [mem_V_prod_iff] at hv
    exact ⟨⟨_, hv.1⟩, ⟨_, hv.2⟩⟩
  · exact ⟨fun x ↦ (v₁ x, v₂ x), mem_V_prod_iff.2 ⟨hv₁, hv₂⟩⟩

/-- For any system `S ⊆ G[X]`, the intersection `Rad ι₁ S ⊓ Rad ι₂ S` is contained in the product
radical `Rad (ι₁.prod ι₂) S`. -/
theorem inf_Rad_le_Rad_prod (ι₁ : G →* H₁) (ι₂ : G →* H₂) (S : Set (GX G X)) :
    Rad ι₁ S ⊓ Rad ι₂ S ≤ Rad (ι₁.prod ι₂) S := by
  intro w hw
  rw [Subgroup.mem_inf, mem_Rad, mem_Rad] at hw
  rw [mem_Rad]
  intro v hv
  rw [mem_V_prod_iff] at hv
  rw [eval_prod_apply, hw.1 _ hv.1, hw.2 _ hv.2, Prod.mk_eq_one]
  exact ⟨rfl, rfl⟩

/-- When `S ⊆ G[X]` admits solutions in both `H₁` and `H₂`, the radical of `S` over `H₁ × H₂`
equals the intersection `Rad ι₁ S ⊓ Rad ι₂ S`. -/
theorem Rad_prod_eq_inf {ι₁ : G →* H₁} {ι₂ : G →* H₂} {S : Set (GX G X)}
    (h₁ : (V ι₁ S).Nonempty) (h₂ : (V ι₂ S).Nonempty) :
    Rad (ι₁.prod ι₂) S = Rad ι₁ S ⊓ Rad ι₂ S := by
  refine le_antisymm (fun w hw ↦ ?_) (inf_Rad_le_Rad_prod ι₁ ι₂ S)
  obtain ⟨v₁₀, hv₁₀⟩ := h₁
  obtain ⟨v₂₀, hv₂₀⟩ := h₂
  rw [mem_Rad] at hw
  rw [Subgroup.mem_inf, mem_Rad, mem_Rad]
  refine ⟨fun v₁ hv₁ ↦ ?_, fun v₂ hv₂ ↦ ?_⟩
  · have h := hw (fun x ↦ (v₁ x, v₂₀ x)) (mem_V_prod_iff.2 ⟨hv₁, hv₂₀⟩)
    exact (Prod.mk_eq_one.1 (eval_prod_apply ι₁ ι₂ _ w ▸ h)).1
  · have h := hw (fun x ↦ (v₁₀ x, v₂ x)) (mem_V_prod_iff.2 ⟨hv₁₀, hv₂⟩)
    exact (Prod.mk_eq_one.1 (eval_prod_apply ι₁ ι₂ _ w ▸ h)).2

/-- The binary direct product of two equationally Noetherian groups over `G` is equationally
Noetherian over `G`. -/
theorem IsEquationallyNoetherian.prod {ι₁ : G →* H₁} {ι₂ : G →* H₂}
    (h₁ : IsEquationallyNoetherian ι₁) (h₂ : IsEquationallyNoetherian ι₂) :
    IsEquationallyNoetherian (ι₁.prod ι₂) := by
  refine isEquationallyNoetherian_iff.2 fun (Y : Type) _ S ↦ ?_
  obtain ⟨S₁, hS₁S, hS₁fin, hV₁⟩ := h₁.exists_finite S
  obtain ⟨S₂, hS₂S, hS₂fin, hV₂⟩ := h₂.exists_finite S
  have hsub : S₁ ∪ S₂ ⊆ S := Set.union_subset hS₁S hS₂S
  refine ⟨S₁ ∪ S₂, hsub, hS₁fin.union hS₂fin, (V_antitone _ hsub).antisymm' fun v hv ↦ ?_⟩
  rw [mem_V_prod_iff] at hv ⊢
  exact ⟨hV₁ ▸ V_antitone _ Set.subset_union_left hv.1,
    hV₂ ▸ V_antitone _ Set.subset_union_right hv.2⟩

/-- Any group admitting an injective `G`-homomorphism into the direct product of two equationally
Noetherian groups over `G` is equationally Noetherian over `G`. -/
theorem IsEquationallyNoetherian.of_injective_prod {ι₁ : G →* H₁} {ι₂ : G →* H₂} {ιK : G →* K}
    (h₁ : IsEquationallyNoetherian ι₁) (h₂ : IsEquationallyNoetherian ι₂)
    (f : GHom ιK (ι₁.prod ι₂)) (hf : Function.Injective f) :
    IsEquationallyNoetherian ιK :=
  (IsEquationallyNoetherian.prod h₁ h₂).of_injective f hf

end Prod

section Pi

variable {G K X : Type*} [Group G] [Group K]

/-- Evaluating a word `w ∈ G[X]` in an indexed direct product `∀ i, H i` with coefficient map
`MonoidHom.pi ι` evaluates at each coordinate `i` along `ι i`. -/
@[scoped simp, scoped grind =]
theorem eval_pi_apply {I : Type*} {H : I → Type*} [∀ i, Group (H i)]
    (ι : ∀ i, G →* H i) (v : X → ∀ i, H i) (w : GX G X) (i : I) :
    eval (MonoidHom.pi ι) v w i = eval (ι i) ((fun f ↦ f i) ∘ v) w := by
  have hcomp : (Pi.evalMonoidHom H i).comp (MonoidHom.pi ι) = ι i :=
    MonoidHom.ext fun _ ↦ rfl
  have hcoe : ⇑(Pi.evalMonoidHom H i) = fun f ↦ f i := rfl
  have h := DFunLike.congr_fun ((Pi.evalMonoidHom H i).comp_eval (ι := MonoidHom.pi ι) (v := v)) w
  simpa only [MonoidHom.comp_apply, Pi.evalMonoidHom_apply, hcomp, hcoe] using h

/-- A tuple `v : X → ∀ i, H i` solves `S ⊆ G[X]` over `MonoidHom.pi ι` if and only if each
coordinate projection `(fun f ↦ f i) ∘ v` solves `S` over `ι i`. -/
theorem mem_V_pi_iff {I : Type*} {H : I → Type*} [∀ i, Group (H i)]
    {ι : ∀ i, G →* H i} {S : Set (GX G X)} {v : X → ∀ i, H i} :
    v ∈ V (MonoidHom.pi ι) S ↔ ∀ i, ((fun f ↦ f i) ∘ v) ∈ V (ι i) S := by
  simp_rw [mem_V]
  refine ⟨fun h i s hs ↦ ?_, fun h s hs ↦ funext fun i ↦ ?_⟩
  · simpa only [eval_pi_apply, Pi.one_apply] using congrFun (h s hs) i
  · simpa only [eval_pi_apply, Pi.one_apply] using h i s hs

/-- The algebraic set of `S ⊆ G[X]` in `∀ i, H i` is the intersection over `i` of the preimages of
`V (ι i) S` under coordinatewise evaluation at `i`. -/
theorem V_pi {I : Type*} {H : I → Type*} [∀ i, Group (H i)]
    (ι : ∀ i, G →* H i) (S : Set (GX G X)) :
    V (MonoidHom.pi ι) S = ⋂ i, ((fun f ↦ f i) ∘ ·) ⁻¹' V (ι i) S := by
  ext v
  simp only [Set.mem_iInter, Set.mem_preimage, mem_V_pi_iff]

/-- A system `S ⊆ G[X]` has a solution in `∀ i, H i` if and only if it has a solution in every
factor `H i`. -/
theorem nonempty_V_pi_iff {I : Type*} {H : I → Type*} [∀ i, Group (H i)]
    {ι : ∀ i, G →* H i} {S : Set (GX G X)} :
    (V (MonoidHom.pi ι) S).Nonempty ↔ ∀ i, (V (ι i) S).Nonempty := by
  refine ⟨fun ⟨v, hv⟩ i ↦ ⟨_, (mem_V_pi_iff.1 hv) i⟩, fun h ↦ ?_⟩
  choose v hv using h
  exact ⟨fun x i ↦ v i x, mem_V_pi_iff.2 hv⟩

/-- For any indexed family `(H i, ι i)` and system `S ⊆ G[X]`, the infimum `⨅ i, Rad (ι i) S` is
contained in `Rad (MonoidHom.pi ι) S`. -/
theorem iInf_Rad_le_Rad_pi {I : Type*} {H : I → Type*} [∀ i, Group (H i)]
    (ι : ∀ i, G →* H i) (S : Set (GX G X)) :
    (⨅ i, Rad (ι i) S) ≤ Rad (MonoidHom.pi ι) S := by
  intro w hw
  rw [Subgroup.mem_iInf] at hw
  rw [mem_Rad]
  intro v hv
  rw [mem_V_pi_iff] at hv
  ext i
  simpa only [eval_pi_apply, Pi.one_apply] using mem_Rad.1 (hw i) _ (hv i)

/-- When `S ⊆ G[X]` admits a solution in every factor `H i`, the radical of `S` over `∀ i, H i`
equals `⨅ i, Rad (ι i) S`. -/
theorem Rad_pi_eq_iInf {I : Type*} {H : I → Type*} [∀ i, Group (H i)]
    {ι : ∀ i, G →* H i} {S : Set (GX G X)} (hS : ∀ i, (V (ι i) S).Nonempty) :
    Rad (MonoidHom.pi ι) S = ⨅ i, Rad (ι i) S := by
  classical
  refine le_antisymm (fun w hw ↦ ?_) (iInf_Rad_le_Rad_pi ι S)
  choose v₀ hv₀ using hS
  rw [mem_Rad] at hw
  rw [Subgroup.mem_iInf]
  intro i
  rw [mem_Rad]
  intro vi hvi
  let v : X → ∀ j, H j := fun x ↦ Function.update (fun j ↦ v₀ j x) i (vi x)
  have hv_same : ((fun f ↦ f i) ∘ v) = vi :=
    funext fun x ↦ Function.update_self i (vi x) (fun j ↦ v₀ j x)
  have hv : v ∈ V (MonoidHom.pi ι) S := by
    rw [mem_V_pi_iff]
    intro j
    by_cases hji : j = i
    · subst hji
      rwa [hv_same]
    · have hv_ne : ((fun f ↦ f j) ∘ v) = v₀ j :=
        funext fun x ↦ Function.update_of_ne hji (vi x) (fun k ↦ v₀ k x)
      rw [hv_ne]
      exact hv₀ j
  have h := congrFun (hw v hv) i
  simpa only [eval_pi_apply, Pi.one_apply, hv_same] using h

/-- A finite direct product `∀ i : I, H i` of equationally Noetherian groups over `G` is
equationally Noetherian over `G`. -/
theorem IsEquationallyNoetherian.pi {I : Type*} {H : I → Type*} [∀ i, Group (H i)] [Finite I]
    {ι : ∀ i, G →* H i} (h : ∀ i, IsEquationallyNoetherian (ι i)) :
    IsEquationallyNoetherian (MonoidHom.pi ι) := by
  refine isEquationallyNoetherian_iff.2 fun (Y : Type) _ S ↦ ?_
  choose T hTS hTfin hTV using fun i ↦ (h i).exists_finite S
  have hsub : (⋃ i, T i) ⊆ S := Set.iUnion_subset hTS
  refine ⟨⋃ i, T i, hsub, Set.finite_iUnion hTfin, (V_antitone _ hsub).antisymm' fun v hv ↦ ?_⟩
  rw [mem_V_pi_iff] at hv ⊢
  intro i
  rw [← hTV i]
  exact V_antitone _ (Set.subset_iUnion T i) (hv i)

/-- Any group admitting an injective `G`-homomorphism into a finite direct product of equationally
Noetherian groups over `G` is equationally Noetherian over `G`. -/
theorem IsEquationallyNoetherian.of_injective_pi {I : Type*} {H : I → Type*} [∀ i, Group (H i)]
    [Finite I] {ι : ∀ i, G →* H i} {ιK : G →* K} (h : ∀ i, IsEquationallyNoetherian (ι i))
    (f : GHom ιK (MonoidHom.pi ι)) (hf : Function.Injective f) :
    IsEquationallyNoetherian ιK :=
  (IsEquationallyNoetherian.pi h).of_injective f hf

/-- For any (possibly infinite) index type `I`, the Cartesian power `I → H` equipped with the
diagonal coefficient homomorphism `MonoidHom.pi (fun _ : I ↦ ι)` is equationally Noetherian
whenever `(H, ι)` is equationally Noetherian. -/
theorem IsEquationallyNoetherian.pi_const {H : Type*} [Group H] (I : Type*) {ι : G →* H}
    (h : IsEquationallyNoetherian ι) :
    IsEquationallyNoetherian (MonoidHom.pi (I := I) fun _ ↦ ι) := by
  refine isEquationallyNoetherian_iff.2 fun (Y : Type) _ S ↦ ?_
  obtain ⟨S₀, hS₀S, hS₀fin, hV⟩ := h.exists_finite S
  refine ⟨S₀, hS₀S, hS₀fin, ?_⟩
  ext v
  simp only [mem_V_pi_iff, hV]

/-- Any group admitting an injective `G`-homomorphism into a Cartesian power `I → H` (with diagonal
coefficients) of an equationally Noetherian group `(H, ι)` is equationally Noetherian over `G`. -/
theorem IsEquationallyNoetherian.of_injective_pi_const {H I : Type*} [Group H] {ι : G →* H}
    {ιK : G →* K} (h : IsEquationallyNoetherian ι)
    (f : GHom ιK (MonoidHom.pi (I := I) fun _ ↦ ι)) (hf : Function.Injective f) :
    IsEquationallyNoetherian ιK :=
  (IsEquationallyNoetherian.pi_const I h).of_injective f hf

end Pi

/-! ### Baumslag–Myasnikov–Roman'kov finite-index ascent theorem -/

section FiniteIndexAscent

variable {G H K : Type*} [Group G] [Group H] [Group K]

private lemma mk'_out (M : Subgroup H) [M.Normal] (r : H ⧸ M) :
    QuotientGroup.mk' M (Quotient.out r) = r :=
  (QuotientGroup.mk'_apply M (Quotient.out r)).trans (QuotientGroup.out_eq' r)

private lemma mem_of_mk'_eq_one {M : Subgroup H} [M.Normal] {x : H}
    (hx : QuotientGroup.mk' M x = 1) : x ∈ M :=
  (QuotientGroup.eq_one_iff x).1 hx

/-- Conjugation on a normal subgroup `M ≤ H` by `h : H`, viewed as an endomorphism of `M`. -/
private def conjSubgroup (M : Subgroup H) [M.Normal] (h : H) : M →* M where
  toFun m := ⟨h * (m : H) * h⁻¹, (inferInstance : M.Normal).conj_mem (m : H) m.2 h⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp only [Subgroup.coe_mul]; group)

@[simp]
private lemma coe_conjSubgroup (M : Subgroup H) [M.Normal] (h : H) (m : M) :
    (conjSubgroup M h m : H) = h * (m : H) * h⁻¹ := rfl

private lemma conjSubgroup_one (M : Subgroup H) [M.Normal] (m : M) :
    conjSubgroup M 1 m = m :=
  Subtype.ext (by simp [coe_conjSubgroup])

private lemma conjSubgroup_mul (M : Subgroup H) [M.Normal] (h₁ h₂ : H) (m : M) :
    conjSubgroup M (h₁ * h₂) m = conjSubgroup M h₁ (conjSubgroup M h₂ m) :=
  Subtype.ext (by simp only [coe_conjSubgroup]; group)

/-- The Schreier defect `δ(h, r) = h t(r) t(π(h t(r)))⁻¹ ∈ M` associated to `Quotient.out` on
`H ⧸ M`. -/
private noncomputable def schreierDefect (M : Subgroup H) [M.Normal] (h : H) (r : H ⧸ M) : M :=
  ⟨h * Quotient.out r * (Quotient.out (QuotientGroup.mk' M (h * Quotient.out r)))⁻¹,
    mem_of_mk'_eq_one (by rw [map_mul, map_inv, mk'_out, mul_inv_cancel])⟩

@[simp]
private lemma coe_schreierDefect (M : Subgroup H) [M.Normal] (h : H) (r : H ⧸ M) :
    (schreierDefect M h r : H) =
      h * Quotient.out r * (Quotient.out (QuotientGroup.mk' M (h * Quotient.out r)))⁻¹ := rfl

private lemma mk'_mul_out (M : Subgroup H) [M.Normal] (h₁ h₂ : H) (r : H ⧸ M) :
    QuotientGroup.mk' M (h₁ * Quotient.out (QuotientGroup.mk' M (h₂ * Quotient.out r))) =
      QuotientGroup.mk' M (h₁ * h₂ * Quotient.out r) := by
  rw [map_mul, mk'_out, ← map_mul, mul_assoc]

private lemma schreierDefect_one (M : Subgroup H) [M.Normal] (r : H ⧸ M) :
    schreierDefect M 1 r = 1 := by
  apply Subtype.ext
  simp only [coe_schreierDefect, one_mul, mk'_out, mul_inv_cancel, Subgroup.coe_one]

private lemma conjSubgroup_schreierDefect_mul (M : Subgroup H) [M.Normal] (h₁ h₂ : H)
    (r : H ⧸ M) :
    conjSubgroup M h₁ (schreierDefect M h₂ r) *
        schreierDefect M h₁ (QuotientGroup.mk' M (h₂ * Quotient.out r)) =
      schreierDefect M (h₁ * h₂) r := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul, coe_conjSubgroup, coe_schreierDefect, mk'_mul_out]
  group

/-- The endomorphism `ψ_h : M[X × (H ⧸ M)] →* M[X × (H ⧸ M)]` twisting coefficients by
`h`-conjugation and variables `(x, r)` by conjugation with `schreierDefect M h r`. -/
private noncomputable def schreierEnd (M : Subgroup H) [M.Normal] (X : Type*) (h : H) :
    GX M (X × (H ⧸ M)) →* GX M (X × (H ⧸ M)) :=
  eval ((inl : M →* GX M (X × (H ⧸ M))).comp (conjSubgroup M h)) fun p ↦
    inl (schreierDefect M h p.2) *
      inr (FreeGroup.of (p.1, QuotientGroup.mk' M (h * Quotient.out p.2))) *
      (inl (schreierDefect M h p.2))⁻¹

@[simp]
private lemma schreierEnd_inl (M : Subgroup H) [M.Normal] (X : Type*) (h : H) (m : M) :
    schreierEnd M X h (inl m) = inl (conjSubgroup M h m) :=
  eval_inl _ _ m

@[simp]
private lemma schreierEnd_inr_of (M : Subgroup H) [M.Normal] (X : Type*) (h : H) (x : X)
    (r : H ⧸ M) :
    schreierEnd M X h (inr (FreeGroup.of (x, r))) =
      inl (schreierDefect M h r) *
        inr (FreeGroup.of (x, QuotientGroup.mk' M (h * Quotient.out r))) *
        (inl (schreierDefect M h r))⁻¹ :=
  eval_inr_of _ _ (x, r)

private lemma schreierEnd_one (M : Subgroup H) [M.Normal] (X : Type*) :
    schreierEnd M X 1 = .id (GX M (X × (H ⧸ M))) := by
  refine hom_ext (MonoidHom.ext fun m ↦ ?_) (FreeGroup.ext_hom _ _ fun ⟨x, r⟩ ↦ ?_)
  · simp [conjSubgroup_one]
  · simp [schreierDefect_one]

private lemma schreierEnd_comp (M : Subgroup H) [M.Normal] (X : Type*) (h₁ h₂ : H) :
    (schreierEnd M X h₁).comp (schreierEnd M X h₂) = schreierEnd M X (h₁ * h₂) := by
  refine hom_ext (MonoidHom.ext fun m ↦ ?_) (FreeGroup.ext_hom _ _ fun ⟨x, r⟩ ↦ ?_)
  · simp [conjSubgroup_mul]
  · simp only [MonoidHom.comp_apply, schreierEnd_inr_of, (schreierEnd M X h₁).map_mul,
      (schreierEnd M X h₁).map_inv, schreierEnd_inl, mk'_mul_out,
      ← conjSubgroup_schreierDefect_mul, inl.map_mul, mul_inv_rev]
    group

/-- The Schreier automorphism action `H →* MulAut (M[X × (H ⧸ M)])`. -/
private noncomputable def schreierAut (M : Subgroup H) [M.Normal] (X : Type*) :
    H →* MulAut (GX M (X × (H ⧸ M))) where
  toFun h :=
    { schreierEnd M X h with
      invFun := schreierEnd M X h⁻¹
      left_inv w := by
        simpa using DFunLike.congr_fun
          ((schreierEnd_comp M X h⁻¹ h).trans
            ((congrArg (schreierEnd M X) (inv_mul_cancel h)).trans (schreierEnd_one M X))) w
      right_inv w := by
        simpa using DFunLike.congr_fun
          ((schreierEnd_comp M X h h⁻¹).trans
            ((congrArg (schreierEnd M X) (mul_inv_cancel h)).trans (schreierEnd_one M X))) w }
  map_one' := MulEquiv.ext fun w ↦ DFunLike.congr_fun (schreierEnd_one M X) w
  map_mul' h₁ h₂ := MulEquiv.ext fun w ↦ (DFunLike.congr_fun (schreierEnd_comp M X h₁ h₂) w).symm

@[simp]
private lemma schreierAut_apply (M : Subgroup H) [M.Normal] (X : Type*) (h : H)
    (w : GX M (X × (H ⧸ M))) :
    schreierAut M X h w = schreierEnd M X h w := rfl

/-- Given coordinates `u : X → M`, the conjugated tuple `ũ(x, r) = t(r) u(x) t(r)⁻¹ ∈ M`. -/
private noncomputable def schreierPoint (M : Subgroup H) [M.Normal] {X : Type*} (u : X → M) :
    X × (H ⧸ M) → M :=
  fun p ↦ conjSubgroup M (Quotient.out p.2) (u p.1)

private lemma subtype_comp_eval_schreierAut (M : Subgroup H) [M.Normal] {X : Type*} (u : X → M)
    (h : H) :
    (M.subtype.comp (eval (.id M) (schreierPoint M u))).comp (schreierAut M X h).toMonoidHom =
      (MulAut.conj h).toMonoidHom.comp (M.subtype.comp (eval (.id M) (schreierPoint M u))) := by
  refine hom_ext (MonoidHom.ext fun m ↦ ?_) (FreeGroup.ext_hom _ _ fun ⟨x, r⟩ ↦ ?_)
  · simp [MulAut.conj_apply]
  · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, schreierAut_apply,
      schreierEnd_inr_of, map_mul, map_inv, eval_inl, MonoidHom.id_apply, eval_inr_of,
      Subgroup.coe_subtype, schreierPoint, coe_conjSubgroup, coe_schreierDefect,
      MulAut.conj_apply]
    group

/-- Evaluation homomorphism `(W, h) ↦ eval_{id_M, ũ}(W) * h` from `M[X × (H ⧸ M)] ⋊ H` to `H`. -/
private noncomputable def schreierEvalHom (M : Subgroup H) [M.Normal] {X : Type*} (u : X → M) :
    GX M (X × (H ⧸ M)) ⋊[schreierAut M X] H →* H :=
  SemidirectProduct.lift (M.subtype.comp (eval (.id M) (schreierPoint M u))) (.id H)
    (subtype_comp_eval_schreierAut M u)

/-- For a coset cell `q : X → H ⧸ M`, the universal homomorphism
`Θ_q : H[X] →* M[X × (H ⧸ M)] ⋊ H` sending `h ↦ (1, h)` and `x ↦ (inr (x, q x), t(q x))`. -/
private noncomputable def schreierTheta (M : Subgroup H) [M.Normal] {X : Type*}
    (q : X → H ⧸ M) : GX H X →* GX M (X × (H ⧸ M)) ⋊[schreierAut M X] H :=
  eval SemidirectProduct.inr fun x ↦
    SemidirectProduct.inl (inr (FreeGroup.of (x, q x))) *
      SemidirectProduct.inr (Quotient.out (q x))

private lemma eval_cosetPoint_eq_schreierTheta (M : Subgroup H) [M.Normal] {X : Type*}
    (q : X → H ⧸ M) (u : X → M) (s : GX H X) :
    eval (.id H) (fun x ↦ Quotient.out (q x) * (u x : H)) s =
      (eval (.id M) (schreierPoint M u) (schreierTheta M q s).left : H) *
        (schreierTheta M q s).right := by
  have hcomp : (schreierEvalHom M u).comp (schreierTheta M q) =
      eval (.id H) (fun x ↦ Quotient.out (q x) * (u x : H)) := by
    rw [schreierTheta, MonoidHom.comp_eval]
    have hinr : (schreierEvalHom M u).comp SemidirectProduct.inr = .id H :=
      SemidirectProduct.lift_comp_inr _ _ _
    have hvar : (schreierEvalHom M u) ∘
        (fun x ↦ SemidirectProduct.inl (inr (FreeGroup.of (x, q x))) *
          SemidirectProduct.inr (Quotient.out (q x))) =
        fun x ↦ Quotient.out (q x) * (u x : H) := by
      funext x
      simp only [Function.comp_apply, map_mul, schreierEvalHom, SemidirectProduct.lift_inl,
        SemidirectProduct.lift_inr, MonoidHom.comp_apply, Subgroup.coe_subtype, eval_inr_of,
        MonoidHom.id_apply, schreierPoint, coe_conjSubgroup]
      group
    rw [hinr, hvar]
  exact (DFunLike.congr_fun hcomp s).symm

private lemma exists_finite_V_eq_on_cosetCell {M : Subgroup H} [M.Normal] [M.FiniteIndex]
    (hM : IsEquationallyNoetherian (.id M)) {X : Type*} [Finite X]
    (S : Set (GX H X)) (q : X → H ⧸ M) :
    ∃ Sq ⊆ S, Sq.Finite ∧
      ∀ v : X → H, (∀ x, QuotientGroup.mk' M (v x) = q x) →
        v ∈ V (.id H) Sq → v ∈ V (.id H) S := by
  have hparam (v : X → H) (hq : ∀ x, QuotientGroup.mk' M (v x) = q x) :
      ∃ u : X → M, v = fun x ↦ Quotient.out (q x) * (u x : H) := by
    refine ⟨fun x ↦ ⟨(Quotient.out (q x))⁻¹ * v x,
      mem_of_mk'_eq_one (by rw [map_mul, map_inv, mk'_out, hq x, inv_mul_cancel])⟩,
      funext fun x ↦ (mul_inv_cancel_left (Quotient.out (q x)) (v x)).symm⟩
  by_cases hex : ∃ s ∈ S, (schreierTheta M q s).right ∉ M
  · obtain ⟨s₀, hs₀S, hs₀M⟩ := hex
    refine ⟨{s₀}, Set.singleton_subset_iff.2 hs₀S, Set.finite_singleton s₀, fun v hq hv ↦ ?_⟩
    obtain ⟨u, rfl⟩ := hparam v hq
    have hs₀_eq := mem_V.1 hv s₀ (Set.mem_singleton s₀)
    rw [eval_cosetPoint_eq_schreierTheta] at hs₀_eq
    have hmem : (schreierTheta M q s₀).right ∈ M := by
      rw [eq_inv_of_mul_eq_one_right hs₀_eq]
      exact M.inv_mem (eval (.id M) (schreierPoint M u) (schreierTheta M q s₀).left).2
    exact False.elim (hs₀M hmem)
  · push Not at hex
    let f : S → GX M (X × (H ⧸ M)) := fun s ↦
      (schreierTheta M q s.1).left * inl ⟨(schreierTheta M q s.1).right, hex s.1 s.2⟩
    have hf_iff (u : X → M) (s : S) :
        eval (.id M) (schreierPoint M u) (f s) = 1 ↔
          eval (.id H) (fun x ↦ Quotient.out (q x) * (u x : H)) s.1 = 1 := by
      rw [eval_cosetPoint_eq_schreierTheta, Subtype.ext_iff]
      simp only [f, map_mul, eval_inl, MonoidHom.id_apply, Subgroup.coe_mul, Subgroup.coe_one]
    obtain ⟨T₀, hT₀_sub, hT₀_fin, hT₀_V⟩ := hM.exists_finite (Set.range f)
    have hpre (t : T₀) : ∃ s : S, f s = t.1 := hT₀_sub t.2
    choose g hg using hpre
    have : Finite T₀ := hT₀_fin.to_subtype
    refine ⟨Set.range fun t : T₀ ↦ (g t).1, ?_, Set.finite_range _, fun v hq hv ↦ ?_⟩
    · rintro _ ⟨t, rfl⟩
      exact (g t).2
    · obtain ⟨u, rfl⟩ := hparam v hq
      have hu : schreierPoint M u ∈ V (.id M) T₀ := by
        rw [mem_V]
        intro w hw
        have hgw : f (g ⟨w, hw⟩) = w := hg ⟨w, hw⟩
        rw [← hgw, hf_iff]
        exact mem_V.1 hv (g ⟨w, hw⟩).1 ⟨⟨w, hw⟩, rfl⟩
      rw [hT₀_V] at hu
      rw [mem_V]
      intro s hs
      rw [← hf_iff u ⟨s, hs⟩]
      exact mem_V.1 hu (f ⟨s, hs⟩) ⟨⟨s, hs⟩, rfl⟩

/-- **Baumslag–Myasnikov–Roman'kov normal finite-index ascent**: if a normal subgroup `M ≤ H` of
finite index is equationally Noetherian over itself, then `H` is equationally Noetherian over
itself. -/
theorem IsEquationallyNoetherian.of_normal_finiteIndex {M : Subgroup H} [M.Normal] [M.FiniteIndex]
    (hM : IsEquationallyNoetherian (.id M)) :
    IsEquationallyNoetherian (.id H) := by
  refine isEquationallyNoetherian_iff.2 fun (Y : Type) _ S ↦ ?_
  choose Sq hSq_sub hSq_fin hSq_sol using exists_finite_V_eq_on_cosetCell hM S
  have hsub : (⋃ q : Y → H ⧸ M, Sq q) ⊆ S := Set.iUnion_subset hSq_sub
  refine ⟨⋃ q, Sq q, hsub, Set.finite_iUnion hSq_fin,
    (V_antitone _ hsub).antisymm' fun v hv ↦ ?_⟩
  exact hSq_sol (fun x ↦ QuotientGroup.mk' M (v x)) v (fun _ ↦ rfl)
    (V_antitone _ (Set.subset_iUnion Sq _) hv)

/-- **Baumslag–Myasnikov–Roman'kov finite-index ascent (identity coefficients)**: if a subgroup
`K ≤ H` of finite index is equationally Noetherian over itself, then `H` is equationally Noetherian
over itself. -/
theorem IsEquationallyNoetherian.of_finiteIndex_id {K : Subgroup H} [K.FiniteIndex]
    (hK : IsEquationallyNoetherian (.id K)) :
    IsEquationallyNoetherian (.id H) := by
  let j : K.normalCore →* K := Subgroup.inclusion K.normalCore_le
  have hCore : IsEquationallyNoetherian (.id K.normalCore) :=
    (hK.comp j).of_injective ⟨j, fun _ ↦ rfl⟩ (Subgroup.inclusion_injective K.normalCore_le)
  exact IsEquationallyNoetherian.of_normal_finiteIndex hCore

/-- **Baumslag–Myasnikov–Roman'kov finite-index ascent**: if a subgroup `K ≤ H` of finite index is
equationally Noetherian over itself, then `H` is equationally Noetherian over every coefficient
homomorphism `ι : G →* H`. -/
theorem IsEquationallyNoetherian.of_finiteIndex {K : Subgroup H} [K.FiniteIndex]
    (hK : IsEquationallyNoetherian (.id K)) (ι : G →* H) :
    IsEquationallyNoetherian ι :=
  MonoidHom.id_comp ι ▸ (IsEquationallyNoetherian.of_finiteIndex_id hK).comp ι

/-- If `f : K →* H` is an injective group homomorphism onto a finite-index subgroup of `H` and `K`
is equationally Noetherian over itself, then `H` is equationally Noetherian over every coefficient
homomorphism `ι : G →* H`. -/
theorem isEquationallyNoetherian_of_injective_finiteIndex (ι : G →* H) (f : K →* H)
    (hf : Function.Injective f) [f.range.FiniteIndex]
    (hK : IsEquationallyNoetherian (.id K)) :
    IsEquationallyNoetherian ι := by
  let e : K ≃* f.range := MonoidHom.ofInjective hf
  have hrange : IsEquationallyNoetherian (.id f.range) :=
    (hK.comp e.symm.toMonoidHom).of_injective ⟨e.symm.toMonoidHom, fun _ ↦ rfl⟩ e.symm.injective
  exact IsEquationallyNoetherian.of_finiteIndex hrange ι

end FiniteIndexAscent

/-! ### Virtually abelian, virtually linear, virtually free, and dihedral groups -/

section VirtuallyNoetherian

variable {G H : Type*} [Group G] [Group H]

/-- **Virtually abelian groups are equationally Noetherian**: if `H` has a commutative subgroup `A`
of finite index, then `H` is equationally Noetherian over every coefficient homomorphism
`ι : G →* H`. -/
theorem isEquationallyNoetherian_of_finiteIndex_comm (ι : G →* H) (A : Subgroup H)
    [A.FiniteIndex] [IsMulCommutative A] :
    IsEquationallyNoetherian ι := by
  let inst : CommGroup A := { (inferInstance : Group A) with
    mul_comm := IsMulCommutative.is_comm.comm }
  exact IsEquationallyNoetherian.of_finiteIndex
    (@isEquationallyNoetherian_of_commGroup A _ A inst (.id A)) ι

/-- **Virtually linear groups are equationally Noetherian**: if `H` has a finite-index subgroup `K`
admitting an injective homomorphism into `Matrix.GeneralLinearGroup n R` over a commutative
Noetherian ring `R`, then `H` is equationally Noetherian over every coefficient homomorphism
`ι : G →* H`. -/
theorem isEquationallyNoetherian_of_finiteIndex_generalLinearGroup
    {R n : Type*} [CommRing R] [IsNoetherianRing R] [Fintype n] [DecidableEq n]
    (ι : G →* H) {K : Subgroup H} [K.FiniteIndex]
    (ρ : K →* Matrix.GeneralLinearGroup n R) (hρ : Function.Injective ρ) :
    IsEquationallyNoetherian ι :=
  IsEquationallyNoetherian.of_finiteIndex
    (isEquationallyNoetherian_of_injective_generalLinearGroup (.id K) ρ hρ) ι

/-- **Virtually free groups are equationally Noetherian**: if `H` has a finite-index subgroup `K`
admitting a `FreeGroupBasis`, then `H` is equationally Noetherian over every coefficient
homomorphism `ι : G →* H`. -/
theorem isEquationallyNoetherian_of_finiteIndex_freeGroupBasis {κ : Type*}
    (ι : G →* H) {K : Subgroup H} [K.FiniteIndex] (b : FreeGroupBasis κ K) :
    IsEquationallyNoetherian ι :=
  have := b.isFreeGroup
  IsEquationallyNoetherian.of_finiteIndex (isEquationallyNoetherian_of_isFreeGroup (.id K)) ι

/-- If `H` has a finite-index subgroup `K` isomorphic to `FreeGroup α`, then `H` is equationally
Noetherian over every coefficient homomorphism `ι : G →* H`. -/
theorem isEquationallyNoetherian_of_finiteIndex_freeGroup {α : Type*}
    (ι : G →* H) {K : Subgroup H} [K.FiniteIndex] (e : K ≃* FreeGroup α) :
    IsEquationallyNoetherian ι :=
  IsEquationallyNoetherian.of_finiteIndex
    ((isEquationallyNoetherian_freeGroup e.toMonoidHom).of_injective
      ⟨e.toMonoidHom, fun _ ↦ rfl⟩ e.injective) ι

/-- Reflection parity homomorphism `DihedralGroup n →* Multiplicative (ZMod 2)` with kernel the
commutative rotation subgroup. -/
private def dihedralParityHom (n : ℕ) : DihedralGroup n →* Multiplicative (ZMod 2) where
  toFun
    | .r _ => 1
    | .sr _ => .ofAdd 1
  map_one' := rfl
  map_mul' := by
    rintro (i | i) (j | j)
    · rfl
    · simp
    · simp
    · simp only [DihedralGroup.sr_mul_sr]
      decide

/-- Every dihedral group `DihedralGroup n` (both finite for `n ≥ 1` and the infinite dihedral group
for `n = 0`) is equationally Noetherian over every coefficient homomorphism
`ι : G →* DihedralGroup n`. -/
theorem isEquationallyNoetherian_dihedralGroup {n : ℕ} (ι : G →* DihedralGroup n) :
    IsEquationallyNoetherian ι := by
  have hcomm : IsMulCommutative (dihedralParityHom n).ker := ⟨⟨by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    ext
    rcases x with i | i
    · rcases y with j | j
      · simp [add_comm]
      · rw [MonoidHom.mem_ker] at hy
        change Multiplicative.ofAdd (1 : ZMod 2) = 1 at hy
        exact absurd hy (by decide)
    · rw [MonoidHom.mem_ker] at hx
      change Multiplicative.ofAdd (1 : ZMod 2) = 1 at hx
      exact absurd hx (by decide)⟩⟩
  exact isEquationallyNoetherian_of_finiteIndex_comm ι (dihedralParityHom n).ker

end VirtuallyNoetherian

/-! ### Non-vacuity and infinite-product sharpness witnesses -/

section Witnesses

/-- Any infinite Cartesian power `κ → DihedralGroup 0` of the infinite dihedral group fails to be
equationally Noetherian over itself. -/
theorem not_isEquationallyNoetherian_pi_dihedralGroup_zero {κ : Type*} [Infinite κ] :
    ¬ IsEquationallyNoetherian (.id (κ → DihedralGroup 0)) :=
  not_isEquationallyNoetherian_pi
    (a := DihedralGroup.r (1 : ZMod 0)) (b := DihedralGroup.sr 0)
    (by simp [Commute, SemiconjBy])

-- Domain-authentic `[Nontrivial]` witness on the infinite dihedral group `DihedralGroup 0`:
-- `DihedralGroup 0` is infinite, noncommutative, and equationally Noetherian over itself (and over
-- every coordinate projection out of `ℕ → DihedralGroup 0`), whereas the countable direct power
-- `ℕ → DihedralGroup 0` is not equationally Noetherian over itself.
example :
    Infinite (DihedralGroup 0) ∧
      ¬ IsMulCommutative (DihedralGroup 0) ∧
      IsEquationallyNoetherian (.id (DihedralGroup 0)) ∧
      (∀ i : ℕ, IsEquationallyNoetherian
        (Pi.evalMonoidHom (fun _ ↦ DihedralGroup 0) i)) ∧
      ¬ IsEquationallyNoetherian (.id (ℕ → DihedralGroup 0)) :=
  ⟨inferInstance,
    DihedralGroup.not_commutative (by decide) (by decide),
    isEquationallyNoetherian_dihedralGroup (.id (DihedralGroup 0)),
    fun i ↦ isEquationallyNoetherian_dihedralGroup
      (Pi.evalMonoidHom (fun _ ↦ DihedralGroup 0) i),
    not_isEquationallyNoetherian_pi_dihedralGroup_zero⟩

end Witnesses

end PaperLib.GroupAlgGeom
