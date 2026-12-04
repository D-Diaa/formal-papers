/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.BottPeriodicity

/-!
# Six-Term Exact Sequence and Pimsner–Voiculescu K-Theory Transfer

Assembles the natural six-term exact sequence in operator $K$-theory for every short exact sequence
$0 \to I \xrightarrow{j} E \xrightarrow{q} Q \to 0$ of complex $C^*$-algebras by combining
`IndexExactness`, `KTheorySuspension`, and `BottPeriodicity`, proves the pure abelian-group
five-lemma for morphisms of exact sequences, and applies it to the natural Toeplitz short exact
sequence

$$0 \to \mathcal{K} \otimes A \to \mathcal{T}(A, \alpha) \to A \rtimes_\alpha \mathbb{Z} \to 0$$

to obtain the **Pimsner–Voiculescu K-theory equivalence transfer theorem**: any equivariant
unital $\ast$-homomorphism $f : (A, \alpha) \to (B, \beta)$ that induces bijections on both
$K_0$ and $K_1$ induces bijections on both $K_0$ and $K_1$ of the crossed products
$A \rtimes_\alpha \mathbb{Z} \to B \rtimes_\beta \mathbb{Z}$.

## Main declarations

- **Exponential connecting map & six-term exactness**: `CStarAlgebra.NonUnitalK0.expMap`,
  `CStarAlgebra.NonUnitalK0.suspEquiv_expMap`, `CStarAlgebra.NonUnitalK0.expMap_ker_eq_range`,
  `CStarAlgebra.NonUnitalK1.ker_map_eq_range_expMap`, `CStarAlgebra.NonUnitalK0.expMap_natural`.
- **Abelian-group five-lemma**: `CStarAlgebra.five_lemma_bijective`.
- **Pimsner–Voiculescu $K$-theory transfer**: `CStarAlgebra.intCrossedProduct_map_k0_k1_bijective`.
-/

@[expose] public section

namespace CStarAlgebra

/-! ### 1. The Exponential Connecting Map and Six-Term Exact Sequence -/

section SixTermExactSequence

universe u

/-- The canonical exponential connecting homomorphism $\partial_0 : K_0(Q) \to_+ K_1(I)$ of a short
exact sequence $0 \to I \xrightarrow{j} E \xrightarrow{q} Q \to 0$, constructed by suspending the
sequence and composing with Bott periodicity `bottEquiv Q` and the suspension isomorphism
`NonUnitalK1.suspEquiv I`. -/
noncomputable def NonUnitalK0.expMap {I E Q : Type u}
    [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra Q]
    {j : I →⋆ₙₐ[ℂ] E} {q : E →⋆ₙₐ[ℂ] Q}
    (hj : Function.Injective j) (hq : Function.Surjective q)
    (hexact : ∀ e, q e = 0 ↔ e ∈ Set.range j) :
    NonUnitalK0 Q →+ NonUnitalK1 I :=
  (NonUnitalK1.suspEquiv I).symm.toAddMonoidHom.comp
    ((NonUnitalK1.indexMap (j := SuspCStar.map j) (q := SuspCStar.map q)
      (SuspCStar.map_injective hj) (SuspCStar.map_surjective hq)
      (SuspCStar.exact hj hexact)).comp (bottEquiv Q).symm.toAddMonoidHom)

/-- Applying `NonUnitalK1.suspEquiv I` to `NonUnitalK0.expMap` recovers the suspended index map
composed with `(bottEquiv Q).symm`. -/
lemma NonUnitalK0.suspEquiv_expMap {I E Q : Type u}
    [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra Q]
    {j : I →⋆ₙₐ[ℂ] E} {q : E →⋆ₙₐ[ℂ] Q}
    (hj : Function.Injective j) (hq : Function.Surjective q)
    (hexact : ∀ e, q e = 0 ↔ e ∈ Set.range j) (x : NonUnitalK0 Q) :
    NonUnitalK1.suspEquiv I (NonUnitalK0.expMap hj hq hexact x) =
      NonUnitalK1.indexMap (j := SuspCStar.map j) (q := SuspCStar.map q)
        (SuspCStar.map_injective hj) (SuspCStar.map_surjective hq)
        (SuspCStar.exact hj hexact) ((bottEquiv Q).symm x) :=
  (NonUnitalK1.suspEquiv I).apply_symm_apply _

/-- **Exactness at $K_0(Q)$**: $\ker \partial_0 = \mathrm{range}\, q_*$. -/
theorem NonUnitalK0.expMap_ker_eq_range {I E Q : Type u}
    [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra Q]
    {j : I →⋆ₙₐ[ℂ] E} {q : E →⋆ₙₐ[ℂ] Q}
    (hj : Function.Injective j) (hq : Function.Surjective q)
    (hexact : ∀ e, q e = 0 ↔ e ∈ Set.range j) (x : NonUnitalK0 Q) :
    NonUnitalK0.expMap hj hq hexact x = 0 ↔ x ∈ Set.range (NonUnitalK0.map q) := by
  have hiff₁ : NonUnitalK0.expMap hj hq hexact x = 0 ↔
      NonUnitalK1.indexMap (j := SuspCStar.map j) (q := SuspCStar.map q)
        (SuspCStar.map_injective hj) (SuspCStar.map_surjective hq)
        (SuspCStar.exact hj hexact) ((bottEquiv Q).symm x) = 0 := by
    rw [← NonUnitalK0.suspEquiv_expMap hj hq hexact x]
    exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ (NonUnitalK1.suspEquiv I).injective
      (by rw [h, map_zero])⟩
  rw [hiff₁, NonUnitalK1.indexMap_ker_eq_range (j := SuspCStar.map j) (q := SuspCStar.map q)]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨bottEquiv E y, ?_⟩
    rw [bottEquiv_natural q, hy, AddEquiv.apply_symm_apply]
  · rintro ⟨e, rfl⟩
    refine ⟨(bottEquiv E).symm e, ?_⟩
    apply (bottEquiv Q).injective
    rw [← bottEquiv_natural q, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- **Exactness at $K_1(I)$**: $\ker j_* = \mathrm{range}\, \partial_0$. -/
theorem NonUnitalK1.ker_map_eq_range_expMap {I E Q : Type u}
    [NonUnitalCStarAlgebra I] [NonUnitalCStarAlgebra E] [NonUnitalCStarAlgebra Q]
    {j : I →⋆ₙₐ[ℂ] E} {q : E →⋆ₙₐ[ℂ] Q}
    (hj : Function.Injective j) (hq : Function.Surjective q)
    (hexact : ∀ e, q e = 0 ↔ e ∈ Set.range j) (x : NonUnitalK1 I) :
    NonUnitalK1.map j x = 0 ↔ x ∈ Set.range (NonUnitalK0.expMap hj hq hexact) := by
  have hiff₁ : NonUnitalK1.map j x = 0 ↔
      NonUnitalK0.map (SuspCStar.map j) (NonUnitalK1.suspEquiv I x) = 0 := by
    rw [NonUnitalK1.suspEquiv_natural j]
    exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ (NonUnitalK1.suspEquiv E).injective
      (by rw [h, map_zero])⟩
  rw [hiff₁, NonUnitalK0.ker_map_eq_range_indexMap (j := SuspCStar.map j) (q := SuspCStar.map q)
    (SuspCStar.map_injective hj) (SuspCStar.map_surjective hq) (SuspCStar.exact hj hexact)]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨bottEquiv Q z, ?_⟩
    apply (NonUnitalK1.suspEquiv I).injective
    rw [NonUnitalK0.suspEquiv_expMap, AddEquiv.symm_apply_apply, hz]
  · rintro ⟨w, rfl⟩
    exact ⟨(bottEquiv Q).symm w, (NonUnitalK0.suspEquiv_expMap hj hq hexact w).symm⟩

/-- **Naturality of the exponential connecting map** $\partial_0$ with respect to morphisms of
short exact sequences. -/
theorem NonUnitalK0.expMap_natural {I₁ E₁ Q₁ I₂ E₂ Q₂ : Type u}
    [NonUnitalCStarAlgebra I₁] [NonUnitalCStarAlgebra E₁] [NonUnitalCStarAlgebra Q₁]
    [NonUnitalCStarAlgebra I₂] [NonUnitalCStarAlgebra E₂] [NonUnitalCStarAlgebra Q₂]
    {j₁ : I₁ →⋆ₙₐ[ℂ] E₁} {q₁ : E₁ →⋆ₙₐ[ℂ] Q₁}
    (hj₁ : Function.Injective j₁) (hq₁ : Function.Surjective q₁)
    (hexact₁ : ∀ e, q₁ e = 0 ↔ e ∈ Set.range j₁)
    {j₂ : I₂ →⋆ₙₐ[ℂ] E₂} {q₂ : E₂ →⋆ₙₐ[ℂ] Q₂}
    (hj₂ : Function.Injective j₂) (hq₂ : Function.Surjective q₂)
    (hexact₂ : ∀ e, q₂ e = 0 ↔ e ∈ Set.range j₂)
    (fI : I₁ →⋆ₙₐ[ℂ] I₂) (fE : E₁ →⋆ₙₐ[ℂ] E₂) (fQ : Q₁ →⋆ₙₐ[ℂ] Q₂)
    (hcomm₁ : ∀ a, fE (j₁ a) = j₂ (fI a)) (hcomm₂ : ∀ e, fQ (q₁ e) = q₂ (fE e))
    (x : NonUnitalK0 Q₁) :
    NonUnitalK1.map fI (NonUnitalK0.expMap hj₁ hq₁ hexact₁ x) =
      NonUnitalK0.expMap hj₂ hq₂ hexact₂ (NonUnitalK0.map fQ x) := by
  apply (NonUnitalK1.suspEquiv I₂).injective
  rw [← NonUnitalK1.suspEquiv_natural fI, NonUnitalK0.suspEquiv_expMap,
    NonUnitalK0.suspEquiv_expMap]
  have hS₁ : ∀ g : SuspCStar I₁,
      SuspCStar.map fE (SuspCStar.map j₁ g) = SuspCStar.map j₂ (SuspCStar.map fI g) := fun g ↦
    Subtype.ext (ContinuousMap.ext fun t ↦ hcomm₁ (g.1 t))
  have hS₂ : ∀ g : SuspCStar E₁,
      SuspCStar.map fQ (SuspCStar.map q₁ g) = SuspCStar.map q₂ (SuspCStar.map fE g) := fun g ↦
    Subtype.ext (ContinuousMap.ext fun t ↦ hcomm₂ (g.1 t))
  rw [NonUnitalK1.indexMap_natural
    (j₁ := SuspCStar.map j₁) (q₁ := SuspCStar.map q₁)
    (j₂ := SuspCStar.map j₂) (q₂ := SuspCStar.map q₂)
    (SuspCStar.map_injective hj₁) (SuspCStar.map_surjective hq₁)
    (SuspCStar.exact hj₁ hexact₁) (SuspCStar.map_injective hj₂) (SuspCStar.map_surjective hq₂)
    (SuspCStar.exact hj₂ hexact₂) (SuspCStar.map fI) (SuspCStar.map fE) (SuspCStar.map fQ)
    hS₁ hS₂]
  congr 1
  apply (bottEquiv Q₂).injective
  rw [← bottEquiv_natural fQ, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

end SixTermExactSequence

/-! ### 2. The Five-Lemma for Abelian Groups -/

section FiveLemma

/-- Pure abelian-group **Five-Lemma**: in a commutative ladder of two 5-term exact sequences, if
`f₁` is surjective, `f₂` and `f₄` are bijective, and `f₅` is injective, then `f₃` is bijective. -/
theorem five_lemma_bijective
    {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Type*}
    [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃] [AddCommGroup A₄] [AddCommGroup A₅]
    [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃] [AddCommGroup B₄] [AddCommGroup B₅]
    (a₁ : A₁ →+ A₂) (a₂ : A₂ →+ A₃) (a₃ : A₃ →+ A₄) (a₄ : A₄ →+ A₅)
    (b₁ : B₁ →+ B₂) (b₂ : B₂ →+ B₃) (b₃ : B₃ →+ B₄) (b₄ : B₄ →+ B₅)
    (f₁ : A₁ →+ B₁) (f₂ : A₂ →+ B₂) (f₃ : A₃ →+ B₃) (f₄ : A₄ →+ B₄) (f₅ : A₅ →+ B₅)
    (hA₂ : ∀ x, a₂ x = 0 ↔ x ∈ Set.range a₁)
    (hA₃ : ∀ x, a₃ x = 0 ↔ x ∈ Set.range a₂)
    (hA₄ : ∀ x, a₄ x = 0 ↔ x ∈ Set.range a₃)
    (hB₂ : ∀ y, b₂ y = 0 ↔ y ∈ Set.range b₁)
    (hB₃ : ∀ y, b₃ y = 0 ↔ y ∈ Set.range b₂)
    (hB₄ : ∀ y, b₄ y = 0 ↔ y ∈ Set.range b₃)
    (hc₁ : ∀ x, f₂ (a₁ x) = b₁ (f₁ x))
    (hc₂ : ∀ x, f₃ (a₂ x) = b₂ (f₂ x))
    (hc₃ : ∀ x, f₄ (a₃ x) = b₃ (f₃ x))
    (hc₄ : ∀ x, f₅ (a₄ x) = b₄ (f₄ x))
    (hf₁ : Function.Surjective f₁)
    (hf₂ : Function.Bijective f₂)
    (hf₄ : Function.Bijective f₄)
    (hf₅ : Function.Injective f₅) :
    Function.Bijective f₃ := by
  constructor
  · refine (injective_iff_map_eq_zero f₃).mpr fun x hx ↦ ?_
    have ha₃ : a₃ x = 0 := hf₄.1 (by rw [hc₃, hx, map_zero, map_zero])
    obtain ⟨y, rfl⟩ := (hA₃ x).mp ha₃
    have hb₂ : b₂ (f₂ y) = 0 := by rw [← hc₂, hx]
    obtain ⟨z', hz'⟩ := (hB₂ (f₂ y)).mp hb₂
    obtain ⟨z, rfl⟩ := hf₁ z'
    have hy : a₁ z = y := hf₂.1 (by rw [hc₁, hz'])
    exact (hA₂ y).mpr ⟨z, hy⟩
  · intro w
    obtain ⟨u, hu⟩ := hf₄.2 (b₃ w)
    have ha₄ : a₄ u = 0 := hf₅ (by
      rw [hc₄, hu, map_zero]
      exact (hB₄ (b₃ w)).mpr ⟨w, rfl⟩)
    obtain ⟨x₁, hx₁⟩ := (hA₄ u).mp ha₄
    have hb₃ : b₃ (w - f₃ x₁) = 0 := by
      rw [map_sub, ← hc₃, hx₁, hu, sub_self]
    obtain ⟨v', hv'⟩ := (hB₃ (w - f₃ x₁)).mp hb₃
    obtain ⟨v, rfl⟩ := hf₂.2 v'
    refine ⟨x₁ + a₂ v, ?_⟩
    rw [map_add, hc₂, hv', add_sub_cancel]

end FiveLemma

/-! ### 3. Pimsner–Voiculescu K-Theory Transfer for $\mathbb{Z}$-Crossed Products -/

section PimsnerVoiculescuTransfer

universe u

private lemma bijective_of_comm_square {G₁ G₂ H₁ H₂ : Type*}
    {e₁ : G₁ → H₁} {e₂ : G₂ → H₂} {f : G₁ → G₂} {g : H₁ → H₂}
    (he₁ : Function.Bijective e₁) (he₂ : Function.Bijective e₂)
    (hsq : ∀ x, g (e₁ x) = e₂ (f x)) (hf : Function.Bijective f) :
    Function.Bijective g := by
  have hcomp : g ∘ e₁ = e₂ ∘ f := funext hsq
  exact (Function.Bijective.of_comp_iff g he₁).mp (hcomp ▸ he₂.comp hf)

/-- **Pimsner–Voiculescu $K$-theory equivalence transfer**: if a unital equivariant
$\ast$-homomorphism $f : (A, \alpha) \to (B, \beta)$ induces bijections on both $K_0$ and $K_1$,
then the induced crossed-product morphism $f \rtimes \mathbb{Z} : A \rtimes_\alpha \mathbb{Z} \to
B \rtimes_\beta \mathbb{Z}$ also induces bijections on both $K_0$ and $K_1$. -/
theorem intCrossedProduct_map_k0_k1_bijective
    {A : Type u} [CStarAlgebra A] {α : A ≃⋆ₐ[ℂ] A}
    {B : Type u} [CStarAlgebra B] {β : B ≃⋆ₐ[ℂ] B}
    (f : A →⋆ₐ[ℂ] B) (hf : ∀ a, f (α a) = β (f a))
    (hf0 : Function.Bijective (NonUnitalK0.map f.toNonUnitalStarAlgHom))
    (hf1 : Function.Bijective (NonUnitalK1.map f.toNonUnitalStarAlgHom)) :
    Function.Bijective (NonUnitalK0.map (IntCrossedProduct.map f hf).toNonUnitalStarAlgHom) ∧
      Function.Bijective (NonUnitalK1.map (IntCrossedProduct.map f hf).toNonUnitalStarAlgHom) := by
  let jA := ToeplitzExt.compactEmbedding A α
  let qA := (ToeplitzExt.quotientMap A α).toNonUnitalStarAlgHom
  let jB := ToeplitzExt.compactEmbedding B β
  let qB := (ToeplitzExt.quotientMap B β).toNonUnitalStarAlgHom
  have hjA : Function.Injective jA := ToeplitzExt.compactEmbedding_injective A α
  have hqA : Function.Surjective qA := ToeplitzExt.quotientMap_surjective A α
  have hexA : ∀ e, qA e = 0 ↔ e ∈ Set.range jA :=
    ToeplitzExt.ker_quotientMap_eq_range_compactEmbedding A α
  have hjB : Function.Injective jB := ToeplitzExt.compactEmbedding_injective B β
  have hqB : Function.Surjective qB := ToeplitzExt.quotientMap_surjective B β
  have hexB : ∀ e, qB e = 0 ↔ e ∈ Set.range jB :=
    ToeplitzExt.ker_quotientMap_eq_range_compactEmbedding B β
  let fI := CompactStabilization.map f.toNonUnitalStarAlgHom
  let fE := (ToeplitzExt.map f hf).toNonUnitalStarAlgHom
  let fQ := (IntCrossedProduct.map f hf).toNonUnitalStarAlgHom
  have hcomm₁ : ∀ a, fE (jA a) = jB (fI a) :=
    DFunLike.congr_fun (ToeplitzExt.map_comp_compactEmbedding f hf)
  have hcomm₂ : ∀ e, fQ (qA e) = qB (fE e) := fun e ↦
    (DFunLike.congr_fun (ToeplitzExt.quotientMap_comp_map f hf) e).symm
  have hfI0 : Function.Bijective (NonUnitalK0.map fI) := by
    refine bijective_of_comm_square
      (NonUnitalK0.map_cornerToCompact_bijective A)
      (NonUnitalK0.map_cornerToCompact_bijective B) (fun x ↦ ?_) hf0
    rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp,
      ← NonUnitalK0.map_comp, CompactStabilization.map_comp_cornerToCompact]
  have hfI1 : Function.Bijective (NonUnitalK1.map fI) := by
    refine bijective_of_comm_square
      (NonUnitalK1.map_cornerToCompact_bijective A)
      (NonUnitalK1.map_cornerToCompact_bijective B) (fun x ↦ ?_) hf1
    rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp,
      ← NonUnitalK1.map_comp, CompactStabilization.map_comp_cornerToCompact]
  have hmap_ofA : fE.comp (ToeplitzExt.ofA A α).toNonUnitalStarAlgHom =
      (ToeplitzExt.ofA B β).toNonUnitalStarAlgHom.comp f.toNonUnitalStarAlgHom :=
    NonUnitalStarAlgHom.ext fun a ↦ ToeplitzExt.map_ofA f hf a
  have hfE0 : Function.Bijective (NonUnitalK0.map fE) := by
    refine bijective_of_comm_square
      (NonUnitalK0.map_toeplitzOfA_bijective A α)
      (NonUnitalK0.map_toeplitzOfA_bijective B β) (fun x ↦ ?_) hf0
    rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp,
      ← NonUnitalK0.map_comp, hmap_ofA]
  have hfE1 : Function.Bijective (NonUnitalK1.map fE) := by
    refine bijective_of_comm_square
      (NonUnitalK1.map_toeplitzOfA_bijective A α)
      (NonUnitalK1.map_toeplitzOfA_bijective B β) (fun x ↦ ?_) hf1
    rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp,
      ← NonUnitalK1.map_comp, hmap_ofA]
  have hsqJ0 : ∀ x, NonUnitalK0.map fE (NonUnitalK0.map jA x) =
      NonUnitalK0.map jB (NonUnitalK0.map fI x) := fun x ↦ by
    rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp,
      ← NonUnitalK0.map_comp]
    exact DFunLike.congr_fun (NonUnitalK0.map_congr hcomm₁) x
  have hsqQ0 : ∀ x, NonUnitalK0.map fQ (NonUnitalK0.map qA x) =
      NonUnitalK0.map qB (NonUnitalK0.map fE x) := fun x ↦ by
    rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← NonUnitalK0.map_comp,
      ← NonUnitalK0.map_comp]
    exact DFunLike.congr_fun (NonUnitalK0.map_congr hcomm₂) x
  have hsqJ1 : ∀ x, NonUnitalK1.map fE (NonUnitalK1.map jA x) =
      NonUnitalK1.map jB (NonUnitalK1.map fI x) := fun x ↦ by
    rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp,
      ← NonUnitalK1.map_comp]
    exact DFunLike.congr_fun (NonUnitalK1.map_congr hcomm₁) x
  have hsqQ1 : ∀ x, NonUnitalK1.map fQ (NonUnitalK1.map qA x) =
      NonUnitalK1.map qB (NonUnitalK1.map fE x) := fun x ↦ by
    rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← NonUnitalK1.map_comp,
      ← NonUnitalK1.map_comp]
    exact DFunLike.congr_fun (NonUnitalK1.map_congr hcomm₂) x
  constructor
  · exact five_lemma_bijective
      (NonUnitalK0.map jA) (NonUnitalK0.map qA)
      (NonUnitalK0.expMap hjA hqA hexA) (NonUnitalK1.map jA)
      (NonUnitalK0.map jB) (NonUnitalK0.map qB)
      (NonUnitalK0.expMap hjB hqB hexB) (NonUnitalK1.map jB)
      (NonUnitalK0.map fI) (NonUnitalK0.map fE) (NonUnitalK0.map fQ)
      (NonUnitalK1.map fI) (NonUnitalK1.map fE)
      (NonUnitalK0.halfExact hjA hqA hexA)
      (NonUnitalK0.expMap_ker_eq_range hjA hqA hexA)
      (NonUnitalK1.ker_map_eq_range_expMap hjA hqA hexA)
      (NonUnitalK0.halfExact hjB hqB hexB)
      (NonUnitalK0.expMap_ker_eq_range hjB hqB hexB)
      (NonUnitalK1.ker_map_eq_range_expMap hjB hqB hexB)
      hsqJ0 hsqQ0
      (NonUnitalK0.expMap_natural hjA hqA hexA hjB hqB hexB fI fE fQ hcomm₁ hcomm₂)
      hsqJ1
      hfI0.2 hfE0 hfI1 hfE1.1
  · exact five_lemma_bijective
      (NonUnitalK1.map jA) (NonUnitalK1.map qA)
      (NonUnitalK1.indexMap hjA hqA hexA) (NonUnitalK0.map jA)
      (NonUnitalK1.map jB) (NonUnitalK1.map qB)
      (NonUnitalK1.indexMap hjB hqB hexB) (NonUnitalK0.map jB)
      (NonUnitalK1.map fI) (NonUnitalK1.map fE) (NonUnitalK1.map fQ)
      (NonUnitalK0.map fI) (NonUnitalK0.map fE)
      (NonUnitalK1.halfExact hjA hqA hexA)
      (NonUnitalK1.indexMap_ker_eq_range hjA hqA hexA)
      (NonUnitalK0.ker_map_eq_range_indexMap hjA hqA hexA)
      (NonUnitalK1.halfExact hjB hqB hexB)
      (NonUnitalK1.indexMap_ker_eq_range hjB hqB hexB)
      (NonUnitalK0.ker_map_eq_range_indexMap hjB hqB hexB)
      hsqJ1 hsqQ1
      (NonUnitalK1.indexMap_natural hjA hqA hexA hjB hqB hexB fI fE fQ hcomm₁ hcomm₂)
      hsqJ0
      hfI1.2 hfE1 hfI0 hfE0.1

end PimsnerVoiculescuTransfer

end CStarAlgebra

end
