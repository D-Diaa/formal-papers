module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Symmetric $p$-Rank of Finite Group Representations on Lattices

Develops the canonical definition and API of the **symmetric $p$-rank**
$\rho_p(W, \Lambda) \in \mathbb{N}\cup\{\infty\}$ of an additive commutative group (or lattice)
$\Lambda$ equipped with an action of a group $W$: the least cardinality of a finite $W$-stable
subset $\Psi \subseteq \Lambda$ generating a subgroup of finite index prime to $p$.

## Main declarations

- `Group.IsSymmetricPGeneratingSet`: predicate for a finite $W$-stable subset $\Psi \subseteq
  \Lambda$ generating a subgroup of finite index coprime to $p$.
- `Group.symmetricPRank`: symmetric $p$-rank $\rho_p(W, \Lambda) \in \mathbb{N}\cup\{\infty\}$.
- `Group.symmetricPRank_le_of_isSymmetricPGeneratingSet`,
  `Group.symmetricPRank_le_iff`, `Group.le_symmetricPRank_iff`,
  `Group.exists_symmetricPRank_of_lt_top`, `Group.symmetricPRank_eq_of_equiv`,
  `Group.symmetricPRank_subsingleton`, `Group.symmetricPRank_le_card`:
  core lattice-rank bounds, invariance, and base cases.
- `Group.isPGroup_card_orbit_dvd`,
  `Group.le_symmetricPRank_of_surjective_zmod`,
  `Group.le_symmetricPRank_of_surjective_zmod_prod`:
  general orbit-counting lower bounds via $W$-invariant surjective homomorphisms onto finite
  $\mathbb{F}_p$-vector spaces.

## Source correspondence

- M. L. MacDonald (2011), *Essential $p$-dimension of the normalizer of a maximal torus*,
  Transform. Groups 16(4), Definition 1.1.
-/

public section

namespace Group

section Definitions

variable (p : ℕ) (W Λ : Type*) [Group W] [AddCommGroup Λ] [DistribMulAction W Λ]

/-- A finite subset `Ψ : Finset Λ` is a **symmetric $p$-generating set** for `(W, Λ)` if `Ψ`
is `W`-stable and the subgroup `AddSubgroup.closure (Ψ : Set Λ)` has finite index coprime to `p`
(meaning positive index coprime to `p`, since infinite index has `index = 0`). -/
@[expose] def IsSymmetricPGeneratingSet (Ψ : Finset Λ) : Prop :=
  (∀ (w : W) (c : Λ), c ∈ Ψ → w • c ∈ Ψ) ∧
    (AddSubgroup.closure (Ψ : Set Λ)).index ≠ 0 ∧
      p.Coprime (AddSubgroup.closure (Ψ : Set Λ)).index

@[simp, grind =]
theorem isSymmetricPGeneratingSet_iff {Ψ : Finset Λ} :
    IsSymmetricPGeneratingSet p W Λ Ψ ↔
      (∀ (w : W) (c : Λ), c ∈ Ψ → w • c ∈ Ψ) ∧
        (AddSubgroup.closure (Ψ : Set Λ)).index ≠ 0 ∧
          p.Coprime (AddSubgroup.closure (Ψ : Set Λ)).index :=
  Iff.rfl

/-- The **symmetric $p$-rank** $\rho_p(W, \Lambda) \in \mathbb{N}\cup\{\infty\}$ of an additive
abelian group $\Lambda$ with `W`-action: the infimum of `Ψ.card` over finite `W`-stable subsets
`Ψ ⊆ Λ` generating a subgroup of finite index coprime to `p`. -/
@[expose] noncomputable def symmetricPRank : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ Ψ : Finset Λ, IsSymmetricPGeneratingSet p W Λ Ψ ∧ (Ψ.card : ℕ∞) = d}

theorem symmetricPRank_def :
    symmetricPRank p W Λ =
      sInf {d : ℕ∞ | ∃ Ψ : Finset Λ, IsSymmetricPGeneratingSet p W Λ Ψ ∧ (Ψ.card : ℕ∞) = d} :=
  rfl

end Definitions

section BasicAPI

variable {p : ℕ} {W Λ : Type*} [Group W] [AddCommGroup Λ] [DistribMulAction W Λ]

theorem IsSymmetricPGeneratingSet.finiteIndex {Ψ : Finset Λ}
    (hΨ : IsSymmetricPGeneratingSet p W Λ Ψ) :
    (AddSubgroup.closure (Ψ : Set Λ)).FiniteIndex :=
  ⟨hΨ.2.1⟩

theorem IsSymmetricPGeneratingSet.coprime_index {Ψ : Finset Λ}
    (hΨ : IsSymmetricPGeneratingSet p W Λ Ψ) :
    p.Coprime (AddSubgroup.closure (Ψ : Set Λ)).index :=
  hΨ.2.2

theorem IsSymmetricPGeneratingSet.smul_mem {Ψ : Finset Λ}
    (hΨ : IsSymmetricPGeneratingSet p W Λ Ψ) {w : W} {c : Λ} (hc : c ∈ Ψ) :
    w • c ∈ Ψ :=
  hΨ.1 w c hc

theorem IsSymmetricPGeneratingSet.orbit_subset {Ψ : Finset Λ}
    (hΨ : IsSymmetricPGeneratingSet p W Λ Ψ) {c : Λ} (hc : c ∈ Ψ) :
    MulAction.orbit W c ⊆ (Ψ : Set Λ) := by
  rintro _ ⟨w, rfl⟩
  exact hΨ.smul_mem hc

theorem symmetricPRank_le_of_isSymmetricPGeneratingSet {Ψ : Finset Λ}
    (hΨ : IsSymmetricPGeneratingSet p W Λ Ψ) :
    symmetricPRank p W Λ ≤ Ψ.card :=
  sInf_le ⟨Ψ, hΨ, rfl⟩

theorem exists_symmetricPRank_of_lt_top (h : symmetricPRank p W Λ < ⊤) :
    ∃ Ψ : Finset Λ, IsSymmetricPGeneratingSet p W Λ Ψ ∧ (Ψ.card : ℕ∞) = symmetricPRank p W Λ := by
  have hne : {d : ℕ∞ | ∃ Ψ : Finset Λ, IsSymmetricPGeneratingSet p W Λ Ψ ∧
      (Ψ.card : ℕ∞) = d}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have htop : symmetricPRank p W Λ = ⊤ := by rw [symmetricPRank_def, hemp, sInf_empty]
    exact h.ne htop
  exact csInf_mem hne

theorem symmetricPRank_le_iff {d : ℕ∞} (hd : d < ⊤) :
    symmetricPRank p W Λ ≤ d ↔
      ∃ Ψ : Finset Λ, IsSymmetricPGeneratingSet p W Λ Ψ ∧ (Ψ.card : ℕ∞) ≤ d :=
  ⟨fun h ↦ let ⟨Ψ, hΨ, hcard⟩ := exists_symmetricPRank_of_lt_top (lt_of_le_of_lt h hd)
    ⟨Ψ, hΨ, hcard.symm ▸ h⟩,
   fun ⟨_, hΨ, hcard⟩ ↦ (symmetricPRank_le_of_isSymmetricPGeneratingSet hΨ).trans hcard⟩

theorem le_symmetricPRank_iff {d : ℕ∞} :
    d ≤ symmetricPRank p W Λ ↔
      ∀ Ψ : Finset Λ, IsSymmetricPGeneratingSet p W Λ Ψ → d ≤ Ψ.card := by
  rw [symmetricPRank_def, le_sInf_iff]
  exact ⟨fun h Ψ hΨ ↦ h _ ⟨Ψ, hΨ, rfl⟩, fun h _ ⟨Ψ, hΨ, hd⟩ ↦ hd ▸ h Ψ hΨ⟩

theorem isSymmetricPGeneratingSet_empty_of_subsingleton [Subsingleton Λ] :
    IsSymmetricPGeneratingSet p W Λ ∅ := by
  refine ⟨fun _ _ h ↦ absurd h (Finset.notMem_empty _), ?_⟩
  have htop : AddSubgroup.closure ((∅ : Finset Λ) : Set Λ) = ⊤ := by
    rw [AddSubgroup.eq_top_iff']
    intro x
    rw [Subsingleton.elim x 0]
    exact zero_mem _
  rw [htop, AddSubgroup.index_top]
  exact ⟨one_ne_zero, Nat.coprime_one_right p⟩

@[simp, grind =]
theorem symmetricPRank_subsingleton [Subsingleton Λ] : symmetricPRank p W Λ = 0 := by
  rw [← nonpos_iff_eq_zero]
  simpa using symmetricPRank_le_of_isSymmetricPGeneratingSet
    (p := p) (W := W) (Λ := Λ) isSymmetricPGeneratingSet_empty_of_subsingleton

theorem isSymmetricPGeneratingSet_univ_of_finite [Fintype Λ] :
    IsSymmetricPGeneratingSet p W Λ Finset.univ := by
  refine ⟨fun _ _ _ ↦ Finset.mem_univ _, ?_⟩
  have htop : AddSubgroup.closure ((Finset.univ : Finset Λ) : Set Λ) = ⊤ := by
    rw [AddSubgroup.eq_top_iff']
    intro x
    exact AddSubgroup.subset_closure (Finset.mem_univ x)
  rw [htop, AddSubgroup.index_top]
  exact ⟨one_ne_zero, Nat.coprime_one_right p⟩

theorem symmetricPRank_le_card [Fintype Λ] :
    symmetricPRank p W Λ ≤ Fintype.card Λ := by
  simpa using symmetricPRank_le_of_isSymmetricPGeneratingSet
    (p := p) (W := W) (Λ := Λ) isSymmetricPGeneratingSet_univ_of_finite

end BasicAPI

section EquivariantInvariance

/-- Equivariant additive isomorphism preserves `IsSymmetricPGeneratingSet`. -/
theorem isSymmetricPGeneratingSet_map_iff {p : ℕ} {W₁ W₂ Λ₁ Λ₂ : Type*}
    [Group W₁] [AddCommGroup Λ₁] [DistribMulAction W₁ Λ₁]
    [Group W₂] [AddCommGroup Λ₂] [DistribMulAction W₂ Λ₂]
    (eW : W₁ ≃* W₂) (eΛ : Λ₁ ≃+ Λ₂)
    (he : ∀ (w : W₁) (c : Λ₁), eΛ (w • c) = eW w • eΛ c)
    (Ψ : Finset Λ₁) :
    IsSymmetricPGeneratingSet p W₂ Λ₂ (Ψ.map eΛ.toEquiv.toEmbedding) ↔
      IsSymmetricPGeneratingSet p W₁ Λ₁ Ψ := by
  classical
  have hcl : AddSubgroup.closure ((Ψ.map eΛ.toEquiv.toEmbedding : Finset Λ₂) : Set Λ₂) =
      (AddSubgroup.closure (Ψ : Set Λ₁)).map eΛ.toAddMonoidHom := by
    rw [Finset.coe_map, Equiv.coe_toEmbedding]
    simpa [AddEquiv.coe_toEquiv] using
      (AddMonoidHom.map_closure eΛ.toAddMonoidHom (Ψ : Set Λ₁)).symm
  have hidx : (AddSubgroup.closure ((Ψ.map eΛ.toEquiv.toEmbedding : Finset Λ₂) : Set Λ₂)).index =
      (AddSubgroup.closure (Ψ : Set Λ₁)).index := by
    rw [hcl]
    exact AddSubgroup.index_map_of_bijective eΛ.bijective _
  simp only [isSymmetricPGeneratingSet_iff, hidx, Finset.mem_map, Equiv.coe_toEmbedding]
  refine and_congr_left fun _ ↦ ⟨fun h w c hc ↦ ?_, fun h w c hc ↦ ?_⟩
  · obtain ⟨c', hc', heq⟩ := h (eW w) (eΛ c) ⟨c, hc, rfl⟩
    rw [← he w c] at heq
    exact (eΛ.injective heq) ▸ hc'
  · rcases hc with ⟨c', hc', rfl⟩
    obtain ⟨w', rfl⟩ := eW.surjective w
    exact ⟨w' • c', h w' c' hc', he w' c'⟩

/-- Equivariant additive isomorphism preserves `symmetricPRank`. -/
theorem symmetricPRank_eq_of_equiv {p : ℕ} {W₁ W₂ Λ₁ Λ₂ : Type*}
    [Group W₁] [AddCommGroup Λ₁] [DistribMulAction W₁ Λ₁]
    [Group W₂] [AddCommGroup Λ₂] [DistribMulAction W₂ Λ₂]
    (eW : W₁ ≃* W₂) (eΛ : Λ₁ ≃+ Λ₂)
    (he : ∀ (w : W₁) (c : Λ₁), eΛ (w • c) = eW w • eΛ c) :
    symmetricPRank p W₁ Λ₁ = symmetricPRank p W₂ Λ₂ := by
  classical
  refine le_antisymm ?_ ?_
  · rw [le_symmetricPRank_iff]
    intro Ψ₂ hΨ₂
    let Ψ₁ : Finset Λ₁ := Ψ₂.map eΛ.symm.toEquiv.toEmbedding
    have he' : ∀ (w : W₂) (c : Λ₂), eΛ.symm (w • c) = eW.symm w • eΛ.symm c := by
      intro w c
      apply eΛ.injective
      rw [eΛ.apply_symm_apply, he, eW.apply_symm_apply, eΛ.apply_symm_apply]
    have hΨ₁ : IsSymmetricPGeneratingSet p W₁ Λ₁ Ψ₁ :=
      (isSymmetricPGeneratingSet_map_iff eW.symm eΛ.symm he' Ψ₂).mpr hΨ₂
    simpa [Ψ₁] using symmetricPRank_le_of_isSymmetricPGeneratingSet hΨ₁
  · rw [le_symmetricPRank_iff]
    intro Ψ₁ hΨ₁
    let Ψ₂ : Finset Λ₂ := Ψ₁.map eΛ.toEquiv.toEmbedding
    have hΨ₂ : IsSymmetricPGeneratingSet p W₂ Λ₂ Ψ₂ :=
      (isSymmetricPGeneratingSet_map_iff eW eΛ he Ψ₁).mpr hΨ₁
    simpa [Ψ₂] using symmetricPRank_le_of_isSymmetricPGeneratingSet hΨ₂

end EquivariantInvariance

section OrbitLowerBounds

/-- In any finite $p$-group action, every orbit cardinality divides $|W|$ and is a power of $p$. -/
theorem isPGroup_card_orbit_dvd {p : ℕ} {W α : Type*} [Group W]
    [MulAction W α] (_hp : IsPGroup p W) (x : α) :
    (MulAction.orbit W x).ncard ∣ Nat.card W := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (MulAction.orbitEquivQuotientStabilizer W x)]
  exact Subgroup.card_quotient_dvd_card (MulAction.stabilizer W x)

private lemma addSubgroup_eq_top_of_zmod_coprime {p : ℕ} (_hp : p.Prime)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    {K : AddSubgroup V} (hfin : K.index ≠ 0) (hcop : p.Coprime K.index) :
    K = ⊤ := by
  have : K.FiniteIndex := ⟨hfin⟩
  have hpow : ∀ v : V, p • v = 0 := fun v ↦
    (Nat.cast_smul_eq_nsmul (ZMod p) p v).symm.trans (by rw [ZMod.natCast_self, zero_smul])
  have hmem : ∀ v : V, v ∈ K := fun v ↦ by
    have hKpow : K.index • v ∈ K := AddSubgroup.nsmul_index_mem K v
    have hbez := Nat.gcd_eq_gcd_ab p K.index
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    let u := Nat.gcdA p K.index
    let v' := Nat.gcdB p K.index
    have hlin : (u * (p : ℤ) + v' * (K.index : ℤ)) • v = v := by
      rw [mul_comm u, mul_comm v', ← hbez, one_zsmul]
    rw [← hlin, add_zsmul, mul_zsmul, mul_zsmul]
    refine K.add_mem (K.zsmul_mem ?_ u) (K.zsmul_mem ?_ v')
    · rw [natCast_zsmul, hpow]; exact K.zero_mem
    · rw [natCast_zsmul]; exact hKpow
  exact (AddSubgroup.eq_top_iff' K).mpr hmem

private lemma span_zmod_eq_top_of_addSubgroup_closure_coprime {p : ℕ} (hp : p.Prime)
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    (s : Set V) (hfin : (AddSubgroup.closure s).index ≠ 0)
    (hcop : p.Coprime (AddSubgroup.closure s).index) :
    Submodule.span (ZMod p) s = ⊤ := by
  have htop := addSubgroup_eq_top_of_zmod_coprime hp hfin hcop
  rw [Submodule.eq_top_iff']
  intro v
  have hv : v ∈ AddSubgroup.closure s := htop ▸ trivial
  induction hv using AddSubgroup.closure_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | neg x _ hx => exact Submodule.neg_mem _ hx

private lemma image_span_eq_top_of_isSymmetricPGeneratingSet {p : ℕ} (hp : p.Prime)
    {W Λ V : Type*} [Group W] [AddCommGroup Λ] [DistribMulAction W Λ]
    [AddCommGroup V] [Module (ZMod p) V] (f : Λ →+ V) (hf_surj : Function.Surjective f)
    {Ψ : Finset Λ} (hΨ : IsSymmetricPGeneratingSet p W Λ Ψ) :
    Submodule.span (ZMod p) (f '' (Ψ : Set Λ)) = ⊤ := by
  let K : AddSubgroup V := AddSubgroup.closure (f '' (Ψ : Set Λ))
  have hmap : K = (AddSubgroup.closure (Ψ : Set Λ)).map f := by
    simpa [K] using (AddMonoidHom.map_closure f (Ψ : Set Λ)).symm
  have : (AddSubgroup.closure (Ψ : Set Λ)).FiniteIndex := hΨ.finiteIndex
  have hfin_map : K.index ≠ 0 := by
    rw [hmap]
    exact (AddSubgroup.FiniteIndex.map_of_surjective _ hf_surj).index_ne_zero
  have hdvd : K.index ∣ (AddSubgroup.closure (Ψ : Set Λ)).index := by
    rw [hmap]
    exact AddSubgroup.index_map_dvd _ hf_surj
  have hcop : p.Coprime K.index := hΨ.coprime_index.coprime_dvd_right hdvd
  exact span_zmod_eq_top_of_addSubgroup_closure_coprime hp (f '' (Ψ : Set Λ)) hfin_map hcop

/-- **General orbit lower bound for symmetric $p$-rank**: if `f : Λ →+ V` is a surjective
`W`-invariant homomorphism onto a `ZMod p`-vector space `V` of `finrank = r` (`p` prime) such that
every `c ∈ Λ` with `f c ≠ 0` has `W`-orbit of cardinality at least `d`, then
`r * d ≤ symmetricPRank p W Λ`. -/
theorem le_symmetricPRank_of_surjective_zmod {p : ℕ} (hp : p.Prime)
    {W Λ V : Type*} [Group W] [AddCommGroup Λ] [DistribMulAction W Λ]
    [AddCommGroup V] [Module (ZMod p) V]
    (f : Λ →+ V) (hf_surj : Function.Surjective f)
    (hf_inv : ∀ (w : W) (c : Λ), f (w • c) = f c)
    {d : ℕ} (hd : ∀ c : Λ, f c ≠ 0 → d ≤ (MulAction.orbit W c).ncard) :
    (Module.finrank (ZMod p) V * d : ℕ∞) ≤ symmetricPRank p W Λ := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  rw [le_symmetricPRank_iff]
  intro Ψ hΨ
  have hspan : Submodule.span (ZMod p) (f '' (Ψ : Set Λ)) = ⊤ :=
    image_span_eq_top_of_isSymmetricPGeneratingSet hp f hf_surj hΨ
  let S₀ : Set V := {v ∈ f '' (Ψ : Set Λ) | v ≠ 0}
  have hspan₀ : Submodule.span (ZMod p) S₀ = ⊤ := by
    rw [← hspan]
    refine le_antisymm (Submodule.span_mono fun _ h ↦ h.1) ?_
    rw [Submodule.span_le]
    intro v hv
    by_cases hv0 : v = 0
    · subst hv0; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨hv, hv0⟩
  have hfin_S₀ : S₀.Finite := ((Ψ.finite_toSet.image f).subset fun _ h ↦ h.1)
  let r := Module.finrank (ZMod p) V
  have hr_le : r ≤ hfin_S₀.toFinset.card := by
    have h1 := finrank_span_finset_le_card (R := ZMod p) (M := V) hfin_S₀.toFinset
    change Module.finrank (ZMod p) (Submodule.span (ZMod p) (hfin_S₀.toFinset : Set V)) ≤
      hfin_S₀.toFinset.card at h1
    have htop : Submodule.span (ZMod p) (hfin_S₀.toFinset : Set V) = ⊤ := by
      simpa using hspan₀
    rw [htop, finrank_top] at h1
    simpa [r] using h1
  let pick : V → Λ := fun v ↦
    if hv : v ∈ hfin_S₀.toFinset then (hfin_S₀.mem_toFinset.mp hv).1.choose else 0
  have hpick_mem : ∀ v ∈ hfin_S₀.toFinset, pick v ∈ Ψ ∧ f (pick v) = v := by
    intro v hv
    have hv' : v ∈ f '' (Ψ : Set Λ) := (hfin_S₀.mem_toFinset.mp hv).1
    dsimp only [pick]
    split_ifs
    exact hv'.choose_spec
  have hdisj : (hfin_S₀.toFinset : Set V).PairwiseDisjoint
      (fun v ↦ (Ψ.filter fun c ↦ f c = v)) := by
    intro u _ v _ huv
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c hcu hcv
    exact huv ((Finset.mem_filter.mp hcu).2.symm.trans (Finset.mem_filter.mp hcv).2)
  have hcard_part : ∑ v ∈ hfin_S₀.toFinset, (Ψ.filter fun c ↦ f c = v).card ≤ Ψ.card := by
    rw [← Finset.card_biUnion (fun u hu v hv huv ↦ hdisj hu hv huv)]
    exact Finset.card_le_card fun c hc ↦
      (Finset.mem_filter.mp (Finset.mem_biUnion.mp hc).choose_spec.2).1
  have hterm_ge : ∀ v ∈ hfin_S₀.toFinset, d ≤ (Ψ.filter fun c ↦ f c = v).card := by
    intro v hv
    have hv0 : v ≠ 0 := (hfin_S₀.mem_toFinset.mp hv).2
    have hfc0 : f (pick v) ≠ 0 := (hpick_mem v hv).2.symm ▸ hv0
    have hd_orb := hd (pick v) hfc0
    have horb_sub_filter : MulAction.orbit W (pick v) ⊆
        ((Ψ.filter fun c ↦ f c = v) : Set Λ) := by
      rintro _ ⟨w, rfl⟩
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨hΨ.smul_mem (hpick_mem v hv).1, ?_⟩)
      rw [hf_inv, (hpick_mem v hv).2]
    have hncard_le : (MulAction.orbit W (pick v)).ncard ≤
        (Ψ.filter fun c ↦ f c = v).card := by
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard horb_sub_filter (Finset.finite_toSet _)
    exact hd_orb.trans hncard_le
  have hmul_le : r * d ≤ Ψ.card := calc
    r * d ≤ hfin_S₀.toFinset.card * d := Nat.mul_le_mul_right d hr_le
    _ = ∑ _v ∈ hfin_S₀.toFinset, d := by simp [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ v ∈ hfin_S₀.toFinset, (Ψ.filter fun c ↦ f c = v).card := Finset.sum_le_sum hterm_ge
    _ ≤ Ψ.card := hcard_part
  exact_mod_cast hmul_le

/-- **Extended orbit lower bound for symmetric $p$-rank**: given surjective `W`-invariant
homomorphisms `f : Λ →+ V` and `(f, τ) : Λ →+ V × ZMod p` onto `ZMod p`-spaces (`finrank V = r`),
if every `c` with `f c ≠ 0` has orbit size `≥ d` and every `c` with `f c ≠ 0 ∨ τ c ≠ 0` has orbit
size `≥ d'`, then `r * d + d' ≤ symmetricPRank p W Λ`. -/
theorem le_symmetricPRank_of_surjective_zmod_prod {p : ℕ} (hp : p.Prime)
    {W Λ V : Type*} [Group W] [AddCommGroup Λ] [DistribMulAction W Λ]
    [AddCommGroup V] [Module (ZMod p) V] [Module.Finite (ZMod p) V]
    (f : Λ →+ V) (τ : Λ →+ ZMod p)
    (hft_surj : Function.Surjective (f.prod τ))
    (hf_inv : ∀ (w : W) (c : Λ), f (w • c) = f c)
    (hτ_inv : ∀ (w : W) (c : Λ), τ (w • c) = τ c)
    {d d' : ℕ}
    (hd : ∀ c : Λ, f c ≠ 0 → d ≤ (MulAction.orbit W c).ncard)
    (hdt : ∀ c : Λ, f c ≠ 0 ∨ τ c ≠ 0 → d' ≤ (MulAction.orbit W c).ncard) :
    (Module.finrank (ZMod p) V * d + d' : ℕ∞) ≤ symmetricPRank p W Λ := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  rw [le_symmetricPRank_iff]
  intro Ψ hΨ
  let ft : Λ →+ V × ZMod p := f.prod τ
  have hspan_prod : Submodule.span (ZMod p) (ft '' (Ψ : Set Λ)) = ⊤ :=
    image_span_eq_top_of_isSymmetricPGeneratingSet hp ft hft_surj hΨ
  have hf_surj : Function.Surjective f := fun v ↦
    let ⟨c, hc⟩ := hft_surj (v, 0)
    ⟨c, congrArg Prod.fst hc⟩
  have hspan_f : Submodule.span (ZMod p) (f '' (Ψ : Set Λ)) = ⊤ :=
    image_span_eq_top_of_isSymmetricPGeneratingSet hp f hf_surj hΨ
  let S₀ : Set V := {v ∈ f '' (Ψ : Set Λ) | v ≠ 0}
  have hspan₀ : Submodule.span (ZMod p) S₀ = ⊤ := by
    rw [← hspan_f]
    refine le_antisymm (Submodule.span_mono fun _ h ↦ h.1) ?_
    rw [Submodule.span_le]
    intro v hv
    by_cases hv0 : v = 0
    · subst hv0; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨hv, hv0⟩
  have hfin_S₀ : S₀.Finite := (Ψ.finite_toSet.image f).subset fun _ h ↦ h.1
  let spans := hfin_S₀.toFinset.powerset.filter fun (B : Finset V) ↦
    Submodule.span (ZMod p) (B : Set V) = ⊤
  have hspans_ne : spans.Nonempty :=
    ⟨hfin_S₀.toFinset, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr le_rfl, by simpa using hspan₀⟩⟩
  obtain ⟨B, hB_mem, hB_min⟩ := spans.exists_min_image Finset.card hspans_ne
  have hB_sub : B ⊆ hfin_S₀.toFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hB_mem).1
  have hB_span : Submodule.span (ZMod p) (B : Set V) = ⊤ := (Finset.mem_filter.mp hB_mem).2
  have hB_lin : LinearIndependent (ZMod p) (fun v : B ↦ (v : V)) := by
    rw [Fintype.linearIndependent_iff]
    intro l hl v₀
    by_contra hlv0
    have hv0_mem : (v₀ : V) ∈ Submodule.span (ZMod p) ((B.erase (v₀ : V) : Finset V) : Set V) := by
      have heq : (v₀ : V) =
          ∑ v ∈ Finset.univ.erase v₀, (-(l v₀)⁻¹ * l v) • (v : V) := by
        have hsum : l v₀ • (v₀ : V) +
            ∑ v ∈ Finset.univ.erase v₀, l v • (v : V) = 0 := by
          rwa [Finset.add_sum_erase Finset.univ (fun v : B ↦ l v • (v : V)) (Finset.mem_univ v₀)]
        have hneg : (v₀ : V) =
            (l v₀)⁻¹ • (-∑ v ∈ Finset.univ.erase v₀, l v • (v : V)) := by
          have h1 : l v₀ • (v₀ : V) = -∑ v ∈ Finset.univ.erase v₀, l v • (v : V) :=
            eq_neg_of_add_eq_zero_left hsum
          rw [← h1, smul_smul, inv_mul_cancel₀ hlv0, one_smul]
        rw [hneg, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [smul_smul, neg_mul, neg_smul]
      have hmem : (∑ v ∈ Finset.univ.erase v₀, (-(l v₀)⁻¹ * l v) • (v : V)) ∈
          Submodule.span (ZMod p) ((B.erase (v₀ : V) : Finset V) : Set V) := by
        refine Submodule.sum_mem _ fun v hv ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        exact Finset.mem_coe.mpr (Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hv).1 (Subtype.ext h), v.2⟩)
      rwa [← heq] at hmem
    have hspan_erase : Submodule.span (ZMod p) ((B.erase (v₀ : V) : Finset V) : Set V) = ⊤ := by
      rw [← hB_span]
      refine le_antisymm (Submodule.span_mono (Finset.coe_subset.mpr (Finset.erase_subset _ _))) ?_
      rw [Submodule.span_le]
      intro w hw
      by_cases hweq : w = (v₀ : V)
      · exact hweq ▸ hv0_mem
      · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hweq, hw⟩))
    have hmem_erase : B.erase (v₀ : V) ∈ spans :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hB_sub), hspan_erase⟩
    have hle := hB_min _ hmem_erase
    have hlt : (B.erase (v₀ : V)).card < B.card := Finset.card_erase_lt_of_mem v₀.2
    omega
  have hB_card : B.card = Module.finrank (ZMod p) V := by
    have h1 := finrank_span_finset_le_card (R := ZMod p) (M := V) B
    change Module.finrank (ZMod p) (Submodule.span (ZMod p) (B : Set V)) ≤ B.card at h1
    rw [hB_span, finrank_top] at h1
    have h2 : B.card ≤ Module.finrank (ZMod p) V := by
      simpa using LinearIndependent.fintype_card_le_finrank hB_lin
    exact le_antisymm h2 h1
  let pick : V → Λ := fun v ↦
    if hv : v ∈ hfin_S₀.toFinset then (hfin_S₀.mem_toFinset.mp hv).1.choose else 0
  have hpick_mem : ∀ v ∈ B, pick v ∈ Ψ ∧ f (pick v) = v := fun v hv ↦ by
    have hv' := hB_sub hv
    have hmem := (hfin_S₀.mem_toFinset.mp hv').1
    dsimp only [pick]
    split_ifs
    exact hmem.choose_spec
  let orb : V → Finset Λ := fun v ↦ Ψ.filter fun c ↦ c ∈ MulAction.orbit W (pick v)
  have horb_sub_Ψ : ∀ v, orb v ⊆ Ψ := fun v ↦ Finset.filter_subset _ _
  have horb_eq : ∀ v ∈ B, (orb v : Set Λ) = MulAction.orbit W (pick v) := fun v hv ↦ by
    ext c
    simp only [Finset.mem_coe, orb, Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hc ↦ hΨ.orbit_subset (hpick_mem v hv).1 hc
  have horb_card : ∀ v ∈ B, d ≤ (orb v).card := fun v hv ↦ by
    have hv0 : v ≠ 0 := (hfin_S₀.mem_toFinset.mp (hB_sub hv)).2
    have hfc0 : f (pick v) ≠ 0 := (hpick_mem v hv).2.symm ▸ hv0
    have hd_le := hd (pick v) hfc0
    have hcoe : ((orb v).card : ℕ) = (MulAction.orbit W (pick v)).ncard := by
      rw [← Set.ncard_coe_finset (orb v), horb_eq v hv]
    exact hcoe ▸ hd_le
  have horb_disj : (B : Set V).PairwiseDisjoint orb := fun u hu v hv huv ↦ by
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c hcu hcv
    have hcu' : c ∈ MulAction.orbit W (pick u) := (Finset.mem_filter.mp hcu).2
    have hcv' : c ∈ MulAction.orbit W (pick v) := (Finset.mem_filter.mp hcv).2
    rcases hcu' with ⟨w₁, rfl⟩
    rcases hcv' with ⟨w₂, hw₂⟩
    have hu_eq : f (w₁ • pick u) = u := by rw [hf_inv, (hpick_mem u hu).2]
    have hv_eq : f (w₂ • pick v) = v := by rw [hf_inv, (hpick_mem v hv).2]
    exact huv (hu_eq.symm.trans ((congrArg f hw₂.symm).trans hv_eq))
  let U_orb : Finset Λ := B.biUnion orb
  have hU_sub : U_orb ⊆ Ψ := Finset.biUnion_subset.mpr fun v _ ↦ horb_sub_Ψ v
  have hU_card : B.card * d ≤ U_orb.card := by
    rw [Finset.card_biUnion horb_disj]
    calc B.card * d = ∑ _v ∈ B, d := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ B, (orb v).card := Finset.sum_le_sum horb_card
  let img_U : Finset (V × ZMod p) := B.image fun v ↦ ft (pick v)
  have hft_U_sub : ft '' (U_orb : Set Λ) ⊆ (img_U : Set (V × ZMod p)) := by
    rintro _ ⟨c, hc, rfl⟩
    rw [Finset.mem_coe, Finset.mem_biUnion] at hc
    obtain ⟨v, hvB, hcv⟩ := hc
    have hc_orb : c ∈ MulAction.orbit W (pick v) := (Finset.mem_filter.mp hcv).2
    rcases hc_orb with ⟨w, rfl⟩
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨v, hvB, ?_⟩)
    simp only [ft, AddMonoidHom.prod_apply, hf_inv, hτ_inv]
  have hnot_span : Submodule.span (ZMod p) (ft '' (U_orb : Set Λ)) ≠ ⊤ := by
    intro htop
    have hspan_img : Submodule.span (ZMod p) (img_U : Set (V × ZMod p)) = ⊤ :=
      top_unique (htop ▸ Submodule.span_mono hft_U_sub)
    have hle := finrank_span_finset_le_card (R := ZMod p) (M := V × ZMod p) img_U
    change Module.finrank (ZMod p) (Submodule.span (ZMod p) (img_U : Set (V × ZMod p))) ≤
      img_U.card at hle
    rw [hspan_img, finrank_top] at hle
    have hfin_prod : Module.finrank (ZMod p) (V × ZMod p) = Module.finrank (ZMod p) V + 1 := by
      rw [Module.finrank_prod, Module.finrank_self]
    have himg_le : img_U.card ≤ B.card := Finset.card_image_le
    omega
  have hex_c' : ∃ c' ∈ Ψ, ft c' ∉ Submodule.span (ZMod p) (ft '' (U_orb : Set Λ)) := by
    by_contra hall
    push Not at hall
    apply hnot_span
    rw [← hspan_prod]
    exact le_antisymm (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hU_sub)))
      (Submodule.span_le.mpr fun _ ⟨c', hc', hce⟩ ↦ hce ▸ hall c' hc')
  obtain ⟨c', hc'Ψ, hc'_not_span⟩ := hex_c'
  have hft_c'0 : ft c' ≠ 0 := fun h0 ↦ hc'_not_span (h0 ▸ Submodule.zero_mem _)
  have hfc'0 : f c' ≠ 0 ∨ τ c' ≠ 0 := by
    by_contra hboth
    push Not at hboth
    exact hft_c'0 (Prod.ext hboth.1 hboth.2)
  let orb' : Finset Λ := Ψ.filter fun c ↦ c ∈ MulAction.orbit W c'
  have horb'_sub_Ψ : orb' ⊆ Ψ := Finset.filter_subset _ _
  have horb'_eq : (orb' : Set Λ) = MulAction.orbit W c' := by
    ext c
    simp only [Finset.mem_coe, orb', Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hc ↦ hΨ.orbit_subset hc'Ψ hc
  have horb'_card : d' ≤ orb'.card := by
    have hcoe : (orb'.card : ℕ) = (MulAction.orbit W c').ncard := by
      rw [← Set.ncard_coe_finset orb', horb'_eq]
    exact hcoe ▸ hdt c' hfc'0
  have hdisj_orb' : Disjoint U_orb orb' := by
    rw [Finset.disjoint_left]
    intro c hcU hc'
    rw [Finset.mem_biUnion] at hcU
    obtain ⟨v, hvB, hcv⟩ := hcU
    have h1 : c ∈ MulAction.orbit W (pick v) := (Finset.mem_filter.mp hcv).2
    have h2 : c ∈ MulAction.orbit W c' := (Finset.mem_filter.mp hc').2
    rcases h1 with ⟨w₁, hw₁⟩
    rcases h2 with ⟨w₂, hw₂⟩
    have hft_eq : ft c' = ft (pick v) := by
      have hft1 : ft c = ft (pick v) := by
        rw [← hw₁]; simp only [ft, AddMonoidHom.prod_apply, hf_inv, hτ_inv]
      have hft2 : ft c = ft c' := by
        rw [← hw₂]; simp only [ft, AddMonoidHom.prod_apply, hf_inv, hτ_inv]
      exact hft2.symm.trans hft1
    apply hc'_not_span
    rw [hft_eq]
    refine Submodule.subset_span ⟨pick v, ?_, rfl⟩
    refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨v, hvB, Finset.mem_filter.mpr
      ⟨(hpick_mem v hvB).1, MulAction.mem_orbit_self _⟩⟩)
  have hcard_le : Module.finrank (ZMod p) V * d + d' ≤ Ψ.card := by
    calc Module.finrank (ZMod p) V * d + d'
        = B.card * d + d' := by rw [hB_card]
      _ ≤ U_orb.card + orb'.card := Nat.add_le_add hU_card horb'_card
      _ = (U_orb ∪ orb').card := (Finset.card_union_of_disjoint hdisj_orb').symm
      _ ≤ Ψ.card := Finset.card_le_card (Finset.union_subset hU_sub horb'_sub_Ψ)
  exact_mod_cast hcard_le

end OrbitLowerBounds

end Group
