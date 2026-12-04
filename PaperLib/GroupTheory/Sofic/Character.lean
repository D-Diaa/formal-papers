/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import PaperLib.GroupTheory.Sofic.CosetTrace
public import PaperLib.GroupTheory.Sofic.Defs

/-!
# Permutation-Character Convex Hulls and Regular-Character Characterization of Sofic Groups

This module develops exact finite permutation character sets `PaperLib.Group.permCharSet`,
finite-index coset character sets `PaperLib.Group.cosetCharSet`, and sofic characters
`PaperLib.Group.IsSoficCharacter` inside the pointwise-convergence space `G → ℂ` of
conjugation-invariant positive-definite group traces `Group.groupTraceSet`. Using orbit
decompositions, block amplifications, disjoint-union sums, and Nielsen–Schreier subgroup freeness,
it establishes convex-hull and pointwise-closure identities together with the free-cover
regular-character characterization of sofic groups (`Group.IsSofic`). All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Group.permCharSet`: the set $\mathcal{P}_{\mathrm{perm}}(G) \subseteq
  (G \to \mathbb{C})$ of exact normalized permutation characters
  $g \mapsto (\mathrm{Tr}(\rho(g)) : \mathbb{C})$ of homomorphisms
  $\rho : G \to* \mathrm{Equiv.Perm}(\mathrm{Fin}\,n)$ with $0 < n$.
- `PaperLib.Group.cosetCharSet`: the set $\mathcal{P}_{\mathrm{coset}}(G) \subseteq
  (G \to \mathbb{C})$ of finite-index coset fixed-point traces
  `PaperLib.Subgroup.cosetFixedTrace H`.
- `PaperLib.Group.IsSoficCharacter`: sofic characters $\varphi : G \to \mathbb{C}$ admitting a
  group surjection $\pi : K \twoheadrightarrow G$ with $\varphi \circ \pi \in
  \overline{\mathcal{P}_{\mathrm{perm}}(K)}$.

## Main results

- `PaperLib.Group.one_mem_permCharSet`, `PaperLib.Group.one_mem_cosetCharSet`,
  `PaperLib.MulAction.fixedPointTrace_mem_permCharSet`,
  `PaperLib.Group.cosetCharSet_subset_permCharSet`,
  `PaperLib.Group.permCharSet_subset_groupTraceSet`,
  `PaperLib.Group.convexHull_cosetCharSet_subset_groupTraceSet`: unit characters, realization of
  nonempty finite $G$-set fixed-point traces in `PaperLib.Group.permCharSet`, and inclusions into
  `Group.groupTraceSet`.
- `PaperLib.Group.comp_mem_permCharSet`, `PaperLib.Group.comp_mem_closure_permCharSet`,
  `PaperLib.Group.mul_mem_permCharSet`, `PaperLib.Group.mul_mem_closure_permCharSet`,
  `PaperLib.Subgroup.coinducedTrace_mem_permCharSet`,
  `PaperLib.Subgroup.coinducedTrace_mem_closure_permCharSet`: closure of
  `PaperLib.Group.permCharSet` and its pointwise closure under homomorphism pullbacks, pointwise
  products, and finite-index subgroup coinduction `PaperLib.Subgroup.coinducedTrace`.
- `PaperLib.Group.permCharSet_subset_convexHull_cosetCharSet`,
  `PaperLib.Group.convexHull_permCharSet_eq_convexHull_cosetCharSet`,
  `PaperLib.Group.convex_closure_permCharSet`,
  `PaperLib.Group.closure_convexHull_cosetCharSet_eq_closure_permCharSet`: orbit convex-hull
  equality, $\mathbb{R}$-convexity of `closure (PaperLib.Group.permCharSet G)`, and coincidence of
  $\overline{\mathrm{conv}_{\mathbb{R}}(\mathcal{P}_{\mathrm{coset}}(G))}$ with
  $\overline{\mathcal{P}_{\mathrm{perm}}(G)}$.
- `PaperLib.Group.isSoficCharacter_const_one`, `PaperLib.Group.not_isSoficCharacter_const_two`,
  `PaperLib.Group.exists_nontrivial_isSoficCharacter`,
  `PaperLib.Group.exists_nontrivial_not_isSoficCharacter`,
  `PaperLib.Group.isSoficCharacter_iff_forall_freeGroup_surjective`,
  `PaperLib.Group.IsSoficCharacter.comp_monoidHom`: nontrivial witnesses, universal free-cover
  characterization, and pullback functoriality along arbitrary group homomorphisms.
- `PaperLib.Group.IsSofic.isSoficCharacter_diracIndicator`,
  `PaperLib.Group.isSofic_of_isSoficCharacter_diracIndicator`,
  `PaperLib.Group.isSofic_iff_isSoficCharacter_diracIndicator`,
  `PaperLib.Group.isSofic_iff_forall_freeGroup_diracIndicator_mem_closure_permCharSet`,
  `PaperLib.Group.isSofic_iff_forall_freeGroup_diracIndicator_mem_closure_convexHull`:
  characterization of soficity of $G$ via its Dirac regular trace `Group.diracIndicator G` on free
  group covers.

## References

- Gábor Elek and Endre Szabó (2005), *Hyperlinearity, essentially free actions and
  $L^2$-invariants. The sofic property*, Mathematische Annalen **332**, 421–441,
  doi:10.1007/s00208-005-0640-8.
- Vladimir G. Pestov (2008), *Hyperlinear and Sofic Groups: A Brief Guide*, Bulletin of Symbolic
  Logic **14** (2008), no. 4, 449–480, doi:10.2178/bsl/1231081461.
- Tullio Ceccherini-Silberstein and Michel Coornaert (2010), *Cellular Automata and Groups*,
  Springer Monographs in Mathematics, Springer, ISBN 978-3-642-14033-4,
  doi:10.1007/978-3-642-14034-1.
- Valerio Capraro and Martino Lupini (2015), *Introduction to Sofic and Hyperlinear Groups and
  Connes' Embedding Conjecture*, Lecture Notes in Mathematics **2136**, Springer,
  ISBN 978-3-319-19332-8, doi:10.1007/978-3-319-19333-5.
- Oren Becker, Alexander Lubotzky, and Andreas Thom (2019), *Stability and invariant random
  subgroups*, Duke Mathematical Journal **168** (2019), no. 12, 2207–2234,
  doi:10.1215/00127094-2019-0024.

## Tags

sofic group, permutation character, coset trace, convex hull, free group
-/

public section

universe u v

/-! ### Part 1: Permutation and coset character sets, closure properties, and coinduction -/

namespace PaperLib.Group

open _root_.Group

section CharSets

/-- The set $\mathcal{P}_{\mathrm{perm}}(G) \subseteq (G \to \mathbb{C})$ of exact finite
permutation characters $g \mapsto (\mathrm{Tr}(\rho(g)) : \mathbb{C})$ arising from homomorphisms
$\rho : G \to* \mathrm{Equiv.Perm}(\mathrm{Fin}\,n)$ with $0 < n$. -/
@[expose]
def permCharSet (G : Type*) [Group G] : Set (G → ℂ) :=
  {φ | ∃ n : ℕ, 0 < n ∧ ∃ ρ : G →* Equiv.Perm (Fin n),
    φ = fun g ↦ ((ρ g).permTrace : ℂ)}

/-- Definitional unfolding of `PaperLib.Group.permCharSet`. -/
theorem permCharSet_def (G : Type*) [Group G] :
    permCharSet G =
      {φ | ∃ n : ℕ, 0 < n ∧ ∃ ρ : G →* Equiv.Perm (Fin n),
        φ = fun g ↦ ((ρ g).permTrace : ℂ)} := rfl

/-- Membership characterization for `PaperLib.Group.permCharSet`. -/
theorem mem_permCharSet_iff {G : Type*} [Group G] {φ : G → ℂ} :
    φ ∈ permCharSet G ↔
      ∃ n : ℕ, 0 < n ∧ ∃ ρ : G →* Equiv.Perm (Fin n),
        φ = fun g ↦ ((ρ g).permTrace : ℂ) := Iff.rfl

/-- The set $\mathcal{P}_{\mathrm{coset}}(G) \subseteq (G \to \mathbb{C})$ of coset fixed-point
traces `PaperLib.Subgroup.cosetFixedTrace H` over all finite-index subgroups $H \le G$. -/
@[expose]
def cosetCharSet (G : Type*) [Group G] : Set (G → ℂ) :=
  {φ | ∃ H : Subgroup G, H.FiniteIndex ∧ φ = PaperLib.Subgroup.cosetFixedTrace H}

/-- Definitional unfolding of `PaperLib.Group.cosetCharSet`. -/
theorem cosetCharSet_def (G : Type*) [Group G] :
    cosetCharSet G =
      {φ | ∃ H : Subgroup G, H.FiniteIndex ∧ φ = PaperLib.Subgroup.cosetFixedTrace H} := rfl

/-- Membership characterization for `PaperLib.Group.cosetCharSet`. -/
theorem mem_cosetCharSet_iff {G : Type*} [Group G] {φ : G → ℂ} :
    φ ∈ cosetCharSet G ↔
      ∃ H : Subgroup G, H.FiniteIndex ∧ φ = PaperLib.Subgroup.cosetFixedTrace H := Iff.rfl

/-- The constant-one character belongs to `PaperLib.Group.permCharSet G`. -/
@[simp]
theorem one_mem_permCharSet (G : Type*) [Group G] : (1 : G → ℂ) ∈ permCharSet G := by
  refine ⟨1, Nat.one_pos, 1, ?_⟩
  ext g
  simp

/-- The constant-one character belongs to `PaperLib.Group.cosetCharSet G`. -/
@[simp]
theorem one_mem_cosetCharSet (G : Type*) [Group G] : (1 : G → ℂ) ∈ cosetCharSet G := by
  refine ⟨⊤, inferInstance, ?_⟩
  ext g
  rw [PaperLib.Subgroup.cosetFixedTrace_apply]
  let _ : Subsingleton (G ⧸ (⊤ : Subgroup G)) :=
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun _ _ ↦ QuotientGroup.eq.mpr (Subgroup.mem_top _)⟩
  let _ : Nonempty (MulAction.fixedBy (G ⧸ (⊤ : Subgroup G)) g) :=
    ⟨⟨((1 : G) : G ⧸ (⊤ : Subgroup G)), Subsingleton.elim _ _⟩⟩
  simp [Nat.card_unique]

end CharSets

end PaperLib.Group

namespace PaperLib.MulAction

open _root_.MulAction

section PermCharBridge

private lemma permChar_eq_fixedPointTrace {G : Type*} [Group G] {n : ℕ} (hn : 0 < n)
    (ρ : G →* Equiv.Perm (Fin n)) :
    (fun g : G ↦ ((ρ g).permTrace : ℂ)) =
      @fixedPointTrace G (Fin n) _ (compHom (Fin n) ρ) := by
  ext g
  let _ : MulAction G (Fin n) := compHom (Fin n) ρ
  rw [Equiv.Perm.permTrace_fin_eq_card_fixed_div hn,
    fixedPointTrace_eq_filter_div_of_fintype G (Fin n) g, Fintype.card_fin]
  push_cast
  rfl

/-- For any nonempty finite $G$-set $X$, `PaperLib.MulAction.fixedPointTrace G X` belongs to
`PaperLib.Group.permCharSet G`. -/
theorem fixedPointTrace_mem_permCharSet (G X : Type*) [Group G] [MulAction G X]
    [Finite X] [Nonempty X] :
    fixedPointTrace G X ∈ PaperLib.Group.permCharSet G := by
  let n := Nat.card X
  have hn : 0 < n := Nat.card_pos
  let e : X ≃ Fin n := Finite.equivFin X
  let ρ : G →* Equiv.Perm (Fin n) :=
    { toFun := fun g ↦ e.symm.trans ((toPerm g).trans e)
      map_one' := by ext i; simp
      map_mul' := fun g₁ g₂ ↦ by ext i; simp [mul_smul] }
  refine ⟨n, hn, ρ, ?_⟩
  rw [permChar_eq_fixedPointTrace hn ρ]
  ext g
  let _ : MulAction G (Fin n) := compHom (Fin n) ρ
  exact fixedPointTrace_congr_equiv e (fun g' x ↦ by
    have hsmul : g' • e x = ρ g' (e x) := rfl
    rw [hsmul]
    simp [ρ]) g

end PermCharBridge

end PaperLib.MulAction

namespace PaperLib.Group

open _root_.Group

section InclusionsAndClosure

/-- Every finite-index coset fixed-point trace in `PaperLib.Group.cosetCharSet G` belongs to
`PaperLib.Group.permCharSet G`. -/
theorem cosetCharSet_subset_permCharSet (G : Type*) [Group G] :
    cosetCharSet G ⊆ permCharSet G := by
  rintro φ ⟨H, _, rfl⟩
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  rw [PaperLib.Subgroup.cosetFixedTrace_def]
  exact PaperLib.MulAction.fixedPointTrace_mem_permCharSet G (G ⧸ H)

/-- Every exact permutation character in `PaperLib.Group.permCharSet G` is a conjugation-invariant
group trace in `Group.groupTraceSet G`. -/
theorem permCharSet_subset_groupTraceSet (G : Type*) [Group G] :
    permCharSet G ⊆ groupTraceSet G := by
  rintro φ ⟨n, hn, ρ, rfl⟩
  rw [mem_groupTraceSet_iff, PaperLib.MulAction.permChar_eq_fixedPointTrace hn ρ]
  let _ : MulAction G (Fin n) := MulAction.compHom (Fin n) ρ
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact PaperLib.MulAction.isGroupTrace_fixedPointTrace G (Fin n)

/-- The $\mathbb{R}$-convex hull of `PaperLib.Group.cosetCharSet G` is contained in
`Group.groupTraceSet G`. -/
theorem convexHull_cosetCharSet_subset_groupTraceSet (G : Type*) [Group G] :
    convexHull ℝ (cosetCharSet G) ⊆ groupTraceSet G :=
  convexHull_min
    ((cosetCharSet_subset_permCharSet G).trans (permCharSet_subset_groupTraceSet G))
    convex_groupTraceSet

/-- Precomposition with any group homomorphism maps `PaperLib.Group.permCharSet G₂` into
`PaperLib.Group.permCharSet G₁`. -/
theorem comp_mem_permCharSet {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (j : G₁ →* G₂) {ψ : G₂ → ℂ} (hψ : ψ ∈ permCharSet G₂) :
    (ψ ∘ j) ∈ permCharSet G₁ := by
  rcases hψ with ⟨n, hn, ρ, rfl⟩
  exact ⟨n, hn, ρ.comp j, rfl⟩

/-- Precomposition with any group homomorphism maps `closure (PaperLib.Group.permCharSet G₂)` into
`closure (PaperLib.Group.permCharSet G₁)`. -/
theorem comp_mem_closure_permCharSet {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (j : G₁ →* G₂) {ψ : G₂ → ℂ} (hψ : ψ ∈ closure (permCharSet G₂)) :
    (ψ ∘ j) ∈ closure (permCharSet G₁) := by
  have hcont : Continuous (fun f : G₂ → ℂ ↦ f ∘ j) :=
    continuous_pi fun x ↦ continuous_apply (j x)
  have himg : (fun f : G₂ → ℂ ↦ f ∘ j) '' permCharSet G₂ ⊆ permCharSet G₁ := by
    rintro _ ⟨_, h, rfl⟩
    exact comp_mem_permCharSet j h
  exact closure_mono himg
    (image_closure_subset_closure_image hcont (Set.mem_image_of_mem _ hψ))

/-- Pointwise product of two exact permutation characters in `PaperLib.Group.permCharSet G` belongs
to `PaperLib.Group.permCharSet G`, witnessed by `Equiv.Perm.finTensor`. -/
theorem mul_mem_permCharSet {G : Type*} [Group G] {φ₁ φ₂ : G → ℂ}
    (hφ₁ : φ₁ ∈ permCharSet G) (hφ₂ : φ₂ ∈ permCharSet G) :
    (φ₁ * φ₂) ∈ permCharSet G := by
  rcases hφ₁ with ⟨m, hm, ρ₁, rfl⟩
  rcases hφ₂ with ⟨n, hn, ρ₂, rfl⟩
  let ρ : G →* Equiv.Perm (Fin (m * n)) :=
    { toFun := fun g ↦ Equiv.Perm.finTensor (ρ₁ g) (ρ₂ g)
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by simp }
  refine ⟨m * n, Nat.mul_pos hm hn, ρ, ?_⟩
  ext g
  simp [ρ, Equiv.Perm.permTrace_finTensor hm hn]

/-- Pointwise product of two functions in `closure (PaperLib.Group.permCharSet G)` belongs to
`closure (PaperLib.Group.permCharSet G)`. -/
theorem mul_mem_closure_permCharSet {G : Type*} [Group G] {φ₁ φ₂ : G → ℂ}
    (hφ₁ : φ₁ ∈ closure (permCharSet G)) (hφ₂ : φ₂ ∈ closure (permCharSet G)) :
    (φ₁ * φ₂) ∈ closure (permCharSet G) := by
  have hf : Continuous (Function.uncurry fun x y : G → ℂ ↦ x * y) :=
    continuous_fst.mul continuous_snd
  exact map_mem_closure₂ (f := fun x y : G → ℂ ↦ x * y) hf hφ₁ hφ₂
    fun _ hx _ hy ↦ mul_mem_permCharSet hx hy

end InclusionsAndClosure

end PaperLib.Group

namespace PaperLib.Subgroup

open _root_.Subgroup

section CoinducedPermChar

variable {G : Type*} [Group G] {N : Subgroup G} {t : G ⧸ N → G}

private lemma card_filter_inducedCosetPerm_eq_sum [Fintype (G ⧸ N)] [DecidableEq (G ⧸ N)]
    (ht : IsNormalizedCosetTransversal N t) (k : ℕ) (ρ₀ : N →* Equiv.Perm (Fin k)) (g : G)
    [DecidablePred fun q : G ⧸ N ↦ g • q = q] :
    (Finset.univ.filter fun p : (G ⧸ N) × Fin k ↦
        inducedCosetPerm ht.coe_eq ρ₀ g p = p).card =
      ∑ q : G ⧸ N, if g • q = q then
        (Finset.univ.filter fun x : Fin k ↦
          ρ₀ (cosetTransversalCocycle ht.coe_eq g q) x = x).card else 0 := by
  classical
  have hfib (q : G ⧸ N) :
      (Finset.univ.filter fun x : Fin k ↦
          inducedCosetPerm ht.coe_eq ρ₀ g (q, x) = (q, x)).card =
        if g • q = q then
          (Finset.univ.filter fun x : Fin k ↦
            ρ₀ (cosetTransversalCocycle ht.coe_eq g q) x = x).card else 0 := by
    by_cases hq : g • q = q <;> simp [hq]
  simp_rw [← hfib, ← Finset.card_sigma]
  refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩)
    (fun ⟨q, x⟩ hp ↦ ?_)
    (fun ⟨q₁, x₁⟩ _ ⟨q₂, x₂⟩ _ hEq ↦ by cases hEq; rfl)
    (fun ⟨q, x⟩ hp ↦ ⟨(q, x), ?_, rfl⟩)
  · rw [Finset.mem_filter] at hp
    exact Finset.mem_sigma.mpr
      ⟨Finset.mem_univ q, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hp.2⟩⟩
  · rw [Finset.mem_sigma] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp.2).2⟩

section WithFiniteIndex

variable [N.FiniteIndex]

/-- For any finite-index subgroup $N \le G$, normalized left-coset transversal $t$, and
$\varphi \in \mathcal{P}_{\mathrm{perm}}(N)$ (`PaperLib.Group.permCharSet N`), the coinduced
trace `PaperLib.Subgroup.coinducedTrace ht φ` belongs to `PaperLib.Group.permCharSet G`. -/
theorem coinducedTrace_mem_permCharSet (ht : IsNormalizedCosetTransversal N t) {φ : N → ℂ}
    (hφ : φ ∈ PaperLib.Group.permCharSet N) :
    coinducedTrace ht φ ∈ PaperLib.Group.permCharSet G := by
  classical
  have : Finite (G ⧸ N) := finite_quotient_of_finiteIndex
  cases nonempty_fintype (G ⧸ N)
  rcases hφ with ⟨k, hk, ρ₀, rfl⟩
  let _ : MulAction G ((G ⧸ N) × Fin k) :=
    MulAction.compHom ((G ⧸ N) × Fin k) (inducedCosetPermHom ht.coe_eq ρ₀)
  have : Nonempty ((G ⧸ N) × Fin k) := ⟨(((1 : G) : G ⧸ N), ⟨0, hk⟩)⟩
  have heq : coinducedTrace ht (fun n ↦ ((ρ₀ n).permTrace : ℂ)) =
      PaperLib.MulAction.fixedPointTrace G ((G ⧸ N) × Fin k) := by
    ext g
    rw [coinducedTrace_eq_sum_div ht _ g,
      PaperLib.MulAction.fixedPointTrace_eq_filter_div_of_fintype G ((G ⧸ N) × Fin k) g,
      Fintype.card_prod, Fintype.card_fin]
    have hact_eq :
        (Finset.univ.filter fun p : (G ⧸ N) × Fin k ↦ g • p = p) =
          (Finset.univ.filter fun p : (G ⧸ N) × Fin k ↦
            inducedCosetPerm ht.coe_eq ρ₀ g p = p) :=
      rfl
    rw [hact_eq, card_filter_inducedCosetPerm_eq_sum ht k ρ₀ g,
      Nat.cast_sum, Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hq : g • q = q
    · simp only [hq, ↓reduceIte, Equiv.Perm.permTrace_fin_eq_card_fixed_div hk,
        Complex.ofReal_div, Complex.ofReal_natCast, div_div, Nat.cast_mul,
        mul_comm (Fintype.card (G ⧸ N) : ℂ)]
    · simp [hq]
  rw [heq]
  exact PaperLib.MulAction.fixedPointTrace_mem_permCharSet G ((G ⧸ N) × Fin k)

/-- For any finite-index subgroup $N \le G$, normalized left-coset transversal $t$, and
$\varphi \in \overline{\mathcal{P}_{\mathrm{perm}}(N)}$ (`closure (PaperLib.Group.permCharSet N)`),
the coinduced trace `PaperLib.Subgroup.coinducedTrace ht φ` belongs to
`closure (PaperLib.Group.permCharSet G)`. -/
theorem coinducedTrace_mem_closure_permCharSet (ht : IsNormalizedCosetTransversal N t) {φ : N → ℂ}
    (hφ : φ ∈ _root_.closure (PaperLib.Group.permCharSet N)) :
    coinducedTrace ht φ ∈ _root_.closure (PaperLib.Group.permCharSet G) := by
  classical
  have : Finite (G ⧸ N) := finite_quotient_of_finiteIndex
  cases nonempty_fintype (G ⧸ N)
  have hcont : Continuous (fun ψ : N → ℂ ↦ coinducedTrace ht ψ) := by
    refine continuous_pi fun g ↦ ?_
    have hfun : (fun ψ : N → ℂ ↦ coinducedTrace ht ψ g) =
        fun ψ : N → ℂ ↦
          (∑ q : G ⧸ N, if g • q = q then ψ (cosetTransversalCocycle ht.coe_eq g q) else 0) /
            (Fintype.card (G ⧸ N) : ℂ) := by
      ext ψ
      exact coinducedTrace_eq_sum_div ht ψ g
    rw [hfun]
    refine Continuous.div_const (continuous_finsetSum _ fun q _ ↦ ?_) _
    by_cases hq : g • q = q
    · simp only [hq, ↓reduceIte]
      exact continuous_apply _
    · simp only [hq, ↓reduceIte]
      exact continuous_const
  have himg : (fun ψ : N → ℂ ↦ coinducedTrace ht ψ) '' PaperLib.Group.permCharSet N ⊆
      PaperLib.Group.permCharSet G := by
    rintro _ ⟨ψ, hψ_mem, rfl⟩
    exact coinducedTrace_mem_permCharSet ht hψ_mem
  exact _root_.closure_mono himg
    (image_closure_subset_closure_image hcont (Set.mem_image_of_mem _ hφ))

end WithFiniteIndex

end CoinducedPermChar

end PaperLib.Subgroup

/-! ### Part 2: Orbit convex-hull identity and convexity of pointwise closure -/

namespace PaperLib.Group

open _root_.Group

section ConvexHullAndClosure

variable (G : Type*) [Group G]

/-- Every exact permutation character in `PaperLib.Group.permCharSet G` lies in the
$\mathbb{R}$-convex hull of `PaperLib.Group.cosetCharSet G`. -/
theorem permCharSet_subset_convexHull_cosetCharSet :
    permCharSet G ⊆ convexHull ℝ (cosetCharSet G) := by
  classical
  rintro φ ⟨n, hn, ρ, rfl⟩
  let _ : MulAction G (Fin n) := MulAction.compHom (Fin n) ρ
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let Ω := Quotient (MulAction.orbitRel G (Fin n))
  let w : Ω → ℝ := fun ω ↦ ((MulAction.stabilizer G ω.out).index : ℝ) / (n : ℝ)
  let z : Ω → (G → ℂ) := fun ω ↦
    PaperLib.Subgroup.cosetFixedTrace (MulAction.stabilizer G ω.out)
  have hw_nn : ∀ ω ∈ (Finset.univ : Finset Ω), 0 ≤ w ω :=
    fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hfin_quot (ω : Ω) : Finite (G ⧸ MulAction.stabilizer G ω.out) :=
    Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer G ω.out)
  have hsum_one : ∑ ω ∈ (Finset.univ : Finset Ω), w ω = 1 := by
    have h1 := PaperLib.MulAction.fixedPointTrace_one G (Fin n)
    rw [PaperLib.MulAction.fixedPointTrace_eq_sum_orbits G (Fin n) 1, Fintype.card_fin] at h1
    have hcoset1 (ω : Ω) :
        PaperLib.Subgroup.cosetFixedTrace (MulAction.stabilizer G ω.out) 1 = 1 := by
      have : (MulAction.stabilizer G ω.out).FiniteIndex :=
        @Subgroup.finiteIndex_of_finite_quotient _ _ _ (hfin_quot ω)
      exact PaperLib.Subgroup.cosetFixedTrace_one (MulAction.stabilizer G ω.out)
    simp_rw [hcoset1, mul_one] at h1
    have hre := congrArg Complex.re h1
    simpa [w] using hre
  have hz_mem : ∀ ω ∈ (Finset.univ : Finset Ω), z ω ∈ cosetCharSet G := fun ω _ ↦
    ⟨MulAction.stabilizer G ω.out,
      @Subgroup.finiteIndex_of_finite_quotient _ _ _ (hfin_quot ω), rfl⟩
  have hcm := (Finset.univ : Finset Ω).centerMass_mem_convexHull hw_nn
    (by rw [hsum_one]; exact one_pos) hz_mem
  rw [Finset.centerMass_eq_of_sum_1 _ _ hsum_one] at hcm
  have heq : (fun g : G ↦ ((ρ g).permTrace : ℂ)) = ∑ ω ∈ Finset.univ, w ω • z ω := by
    rw [PaperLib.MulAction.permChar_eq_fixedPointTrace hn ρ]
    ext g
    rw [PaperLib.MulAction.fixedPointTrace_eq_sum_orbits G (Fin n) g,
      Fintype.card_fin, Finset.sum_apply]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    simp [w, z, Complex.real_smul]
  rwa [← heq] at hcm

/-- The $\mathbb{R}$-convex hulls of `PaperLib.Group.permCharSet G` and
`PaperLib.Group.cosetCharSet G` coincide:
$\mathrm{conv}_{\mathbb{R}}(\mathcal{P}_{\mathrm{perm}}(G)) =
\mathrm{conv}_{\mathbb{R}}(\mathcal{P}_{\mathrm{coset}}(G))$. -/
theorem convexHull_permCharSet_eq_convexHull_cosetCharSet :
    convexHull ℝ (permCharSet G) = convexHull ℝ (cosetCharSet G) :=
  Set.Subset.antisymm
    (convexHull_min (permCharSet_subset_convexHull_cosetCharSet G) (convex_convexHull ℝ _))
    (convexHull_mono (cosetCharSet_subset_permCharSet G))

private lemma rational_convex_comb_mem_permCharSet
    {φ₁ φ₂ : G → ℂ} (hφ₁ : φ₁ ∈ permCharSet G) (hφ₂ : φ₂ ∈ permCharSet G)
    {p q : ℕ} (hpq : 0 < p + q) :
    ((p : ℝ) / ((p + q : ℕ) : ℝ)) • φ₁ + ((q : ℝ) / ((p + q : ℕ) : ℝ)) • φ₂ ∈
      permCharSet G := by
  rcases hφ₁ with ⟨m, hm, ρ₁, rfl⟩
  rcases hφ₂ with ⟨n, hn, ρ₂, rfl⟩
  let N : ℕ := p * (m * n) + q * (m * n)
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · have hq : 0 < q := by omega
      dsimp [N]
      positivity
    · have hpmn : 0 < p * (m * n) := Nat.mul_pos hp (Nat.mul_pos hm hn)
      dsimp [N]
      omega
  have heq₁ : m * (p * n) = p * (m * n) := by ring
  have heq₂ : n * (q * m) = q * (m * n) := by ring
  let α₁ : G →* Equiv.Perm (Fin (p * (m * n))) :=
    { toFun := fun g ↦ (finCongr heq₁).permCongr (Equiv.Perm.finAmplify (p * n) (ρ₁ g))
      map_one' := by ext x; simp
      map_mul' := fun g₁ g₂ ↦ by ext x; simp [Equiv.Perm.mul_apply] }
  let α₂ : G →* Equiv.Perm (Fin (q * (m * n))) :=
    { toFun := fun g ↦ (finCongr heq₂).permCongr (Equiv.Perm.finAmplify (q * m) (ρ₂ g))
      map_one' := by ext x; simp
      map_mul' := fun g₁ g₂ ↦ by ext x; simp [Equiv.Perm.mul_apply] }
  let ρ : G →* Equiv.Perm (Fin N) :=
    { toFun := fun g ↦ Equiv.Perm.finDisjointSum (α₁ g) (α₂ g)
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by simp }
  have htr₁ (g : G) :
      ((p * (m * n) : ℕ) : ℝ) * (α₁ g).permTrace =
        ((p * (m * n) : ℕ) : ℝ) * (ρ₁ g).permTrace := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · change ((p * (m * n) : ℕ) : ℝ) *
          ((finCongr heq₁).permCongr (Equiv.Perm.finAmplify (p * n) (ρ₁ g))).permTrace = _
      rw [Equiv.Perm.permTrace_permCongr, Equiv.Perm.permTrace_finAmplify (Nat.mul_pos hp hn)]
  have htr₂ (g : G) :
      ((q * (m * n) : ℕ) : ℝ) * (α₂ g).permTrace =
        ((q * (m * n) : ℕ) : ℝ) * (ρ₂ g).permTrace := by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    · change ((q * (m * n) : ℕ) : ℝ) *
          ((finCongr heq₂).permCongr (Equiv.Perm.finAmplify (q * m) (ρ₂ g))).permTrace = _
      rw [Equiv.Perm.permTrace_permCongr, Equiv.Perm.permTrace_finAmplify (Nat.mul_pos hq hm)]
  refine ⟨N, hN, ρ, ?_⟩
  ext g
  have hsum_tr := Equiv.Perm.mul_permTrace_finDisjointSum (α₁ g) (α₂ g)
  rw [htr₁ g, htr₂ g] at hsum_tr
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hmn_ne : ((m * n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hm hn).ne'
  have hreal_eq :
      ((p : ℝ) / ((p + q : ℕ) : ℝ)) * (ρ₁ g).permTrace +
        ((q : ℝ) / ((p + q : ℕ) : ℝ)) * (ρ₂ g).permTrace = (ρ g).permTrace := by
    have hN_eq : (N : ℝ) = ((p + q : ℕ) : ℝ) * ((m * n : ℕ) : ℝ) := by
      dsimp [N]
      push_cast
      ring
    have h1 : (ρ g).permTrace * (N : ℝ) =
        (((p : ℝ) * (ρ₁ g).permTrace + (q : ℝ) * (ρ₂ g).permTrace) * ((m * n : ℕ) : ℝ)) := by
      dsimp [ρ, N] at hsum_tr ⊢
      calc
        (Equiv.Perm.finDisjointSum (α₁ g) (α₂ g)).permTrace *
            ((p * (m * n) + q * (m * n) : ℕ) : ℝ) =
            ((p * (m * n) + q * (m * n) : ℕ) : ℝ) *
              (Equiv.Perm.finDisjointSum (α₁ g) (α₂ g)).permTrace := mul_comm _ _
        _ = ((p * (m * n) : ℕ) : ℝ) * (ρ₁ g).permTrace +
              ((q * (m * n) : ℕ) : ℝ) * (ρ₂ g).permTrace := hsum_tr
        _ = ((p : ℝ) * (ρ₁ g).permTrace + (q : ℝ) * (ρ₂ g).permTrace) * ((m * n : ℕ) : ℝ) := by
            push_cast; ring
    symm
    rw [(eq_div_iff hN_ne).mpr h1, hN_eq, mul_div_mul_right _ _ hmn_ne, add_div,
      mul_div_right_comm, mul_div_right_comm]
  simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
  exact_mod_cast hreal_eq

private lemma tendsto_floor_div_succ {a : ℝ} (ha : 0 ≤ a) :
    Filter.Tendsto (fun k : ℕ ↦ (⌊a * ((k + 1 : ℕ) : ℝ)⌋₊ : ℝ) / ((k + 1 : ℕ) : ℝ))
      Filter.atTop (nhds a) := by
  have h0 : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlower : Filter.Tendsto (fun k : ℕ ↦ a - 1 / ((k : ℝ) + 1)) Filter.atTop (nhds a) := by
    simpa using (tendsto_const_nhds (x := a)).sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards with k
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hdiv := (div_lt_div_iff_of_pos_right hk_pos).mpr
      (Nat.sub_one_lt_floor (a * ((k + 1 : ℕ) : ℝ)))
    have h_eq : (a * ((k + 1 : ℕ) : ℝ) - 1) / ((k + 1 : ℕ) : ℝ) = a - 1 / ((k : ℝ) + 1) := by
      push_cast; field_simp
    linarith
  · filter_upwards with k
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    exact (div_le_iff₀ hk_pos).mpr (Nat.floor_le (mul_nonneg ha (Nat.cast_nonneg _)))

/-- The pointwise closure `closure (PaperLib.Group.permCharSet G)` in $G \to \mathbb{C}$ is
convex over $\mathbb{R}$. -/
theorem convex_closure_permCharSet :
    Convex ℝ (closure (permCharSet G)) := by
  intro x hx y hy a b ha _ hab
  have ha1 : a ≤ 1 := by linarith
  -- Step 1: extend rational convex combinations to `closure (permCharSet G)` by continuity.
  have h_approx (p q : ℕ) (hpq : 0 < p + q) :
      ((p : ℝ) / ((p + q : ℕ) : ℝ)) • x + ((q : ℝ) / ((p + q : ℕ) : ℝ)) • y ∈
        closure (permCharSet G) := by
    let c₁ : ℝ := (p : ℝ) / ((p + q : ℕ) : ℝ)
    let c₂ : ℝ := (q : ℝ) / ((p + q : ℕ) : ℝ)
    have hf : Continuous (Function.uncurry fun x' y' : G → ℂ ↦ c₁ • x' + c₂ • y') :=
      (continuous_fst.const_smul c₁).add (continuous_snd.const_smul c₂)
    exact map_mem_closure₂ (f := fun x' y' : G → ℂ ↦ c₁ • x' + c₂ • y') hf hx hy
      fun _ hx' _ hy' ↦ rational_convex_comb_mem_permCharSet G hx' hy' hpq
  -- Step 2: approximate `(a, b)` by `(p k / (k + 1), q k / (k + 1))` with `p k + q k = k + 1`.
  let p : ℕ → ℕ := fun k ↦ ⌊a * ((k + 1 : ℕ) : ℝ)⌋₊
  let q : ℕ → ℕ := fun k ↦ (k + 1) - p k
  have hp_le (k : ℕ) : p k ≤ k + 1 :=
    Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) ha1)
  have hpq_eq (k : ℕ) : p k + q k = k + 1 := Nat.add_sub_of_le (hp_le k)
  have hp_tendsto : Filter.Tendsto (fun k : ℕ ↦ (p k : ℝ) / ((p k + q k : ℕ) : ℝ))
      Filter.atTop (nhds a) := by
    simp_rw [hpq_eq]
    exact tendsto_floor_div_succ ha
  have hq_tendsto : Filter.Tendsto (fun k : ℕ ↦ (q k : ℝ) / ((p k + q k : ℕ) : ℝ))
      Filter.atTop (nhds b) := by
    have hq_eq (k : ℕ) : (q k : ℝ) / ((p k + q k : ℕ) : ℝ) =
        1 - (p k : ℝ) / ((p k + q k : ℕ) : ℝ) := by
      have hk_ne : (((p k + q k : ℕ) : ℝ)) ≠ 0 := by rw [hpq_eq]; positivity
      rw [one_sub_div hk_ne]
      congr 1
      have hsub : (p k + q k : ℝ) - (p k : ℝ) = (q k : ℝ) := add_sub_cancel_left _ _
      exact_mod_cast hsub.symm
    simp_rw [hq_eq]
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]
    exact (tendsto_const_nhds (x := (1 : ℝ))).sub hp_tendsto
  -- Step 3: pass to the limit in the closed set `closure (permCharSet G)`.
  have htend :
      Filter.Tendsto (fun k : ℕ ↦
        ((p k : ℝ) / ((p k + q k : ℕ) : ℝ)) • x + ((q k : ℝ) / ((p k + q k : ℕ) : ℝ)) • y)
        Filter.atTop (nhds (a • x + b • y)) :=
    (hp_tendsto.smul_const x).add (hq_tendsto.smul_const y)
  exact isClosed_closure.mem_of_tendsto htend
    (Filter.Eventually.of_forall fun k ↦ h_approx (p k) (q k) (by rw [hpq_eq]; omega))

/-- Pointwise closure of the convex hull of finite-index coset traces equals the pointwise closure
of exact permutation characters:
$\overline{\mathrm{conv}_{\mathbb{R}}(\mathcal{P}_{\mathrm{coset}}(G))} =
\overline{\mathcal{P}_{\mathrm{perm}}(G)}$. -/
theorem closure_convexHull_cosetCharSet_eq_closure_permCharSet :
    closure (convexHull ℝ (cosetCharSet G)) = closure (permCharSet G) := by
  rw [← convexHull_permCharSet_eq_convexHull_cosetCharSet]
  exact Set.Subset.antisymm
    (closure_minimal (convexHull_min subset_closure (convex_closure_permCharSet G))
      isClosed_closure)
    (closure_mono (subset_convexHull ℝ _))

end ConvexHullAndClosure

/-! ### Part 3: Sofic characters and free-cover regular-character criterion -/

section SoficCharacters

/-- A function $\varphi : G \to \mathbb{C}$ is a *sofic character*
(`PaperLib.Group.IsSoficCharacter`) if there exist a group $K$ (in the same universe as $G$) and a
surjective homomorphism $\pi : K \to* G$ such that the pullback $\varphi \circ \pi$ lies in the
pointwise closure `closure (PaperLib.Group.permCharSet K)`. -/
@[expose]
def IsSoficCharacter {G : Type u} [Group G] (φ : G → ℂ) : Prop :=
  ∃ (K : Type u) (instK : Group K) (π : K →* G),
    Function.Surjective π ∧ (φ ∘ π) ∈ closure (@permCharSet K instK)

/-- Definitional unfolding of `PaperLib.Group.IsSoficCharacter`. -/
theorem isSoficCharacter_def {G : Type u} [Group G] (φ : G → ℂ) :
    IsSoficCharacter φ =
      ∃ (K : Type u) (instK : Group K) (π : K →* G),
        Function.Surjective π ∧ (φ ∘ π) ∈ closure (@permCharSet K instK) := rfl

/-- Logical characterization of `PaperLib.Group.IsSoficCharacter`. -/
theorem isSoficCharacter_iff {G : Type u} [Group G] (φ : G → ℂ) :
    IsSoficCharacter φ ↔
      ∃ (K : Type u) (instK : Group K) (π : K →* G),
        Function.Surjective π ∧ (φ ∘ π) ∈ closure (@permCharSet K instK) := Iff.rfl

/-- On any group $G$, the constant function `1 : G → ℂ` is a sofic character. -/
@[simp]
theorem isSoficCharacter_one (G : Type u) [Group G] :
    IsSoficCharacter (1 : G → ℂ) := by
  refine ⟨G, inferInstance, MonoidHom.id G, Function.surjective_id, subset_closure ?_⟩
  exact one_mem_permCharSet G

/-- On any group $G$, the constant function $1 : G \to \mathbb{C}$ is a sofic character. -/
theorem isSoficCharacter_const_one (G : Type u) [Group G] :
    IsSoficCharacter (fun _ ↦ (1 : ℂ) : G → ℂ) :=
  isSoficCharacter_one G

/-- On any group $G$, the constant function $2 : G \to \mathbb{C}$ is not a sofic character. -/
theorem not_isSoficCharacter_const_two (G : Type u) [Group G] :
    ¬ IsSoficCharacter (fun _ ↦ (2 : ℂ) : G → ℂ) := by
  rintro ⟨K, _, π, _, hcl⟩
  have hclosed : IsClosed {ψ : K → ℂ | ψ 1 = 1} :=
    isClosed_eq (continuous_apply 1) continuous_const
  have hsub : permCharSet K ⊆ {ψ : K → ℂ | ψ 1 = 1} := by
    rintro ψ ⟨n, _, ρ, rfl⟩
    simp
  have hmem := (closure_minimal hsub hclosed) hcl
  simp only [Set.mem_ofPred_eq, Function.comp_apply] at hmem
  norm_num at hmem

/-- Non-vacuity witness on a nontrivial group: `Multiplicative ℤ` carries a sofic character. -/
theorem exists_nontrivial_isSoficCharacter :
    ∃ (G : Type) (instG : Group G), Nontrivial G ∧ ∃ φ : G → ℂ, @IsSoficCharacter G instG φ :=
  ⟨Multiplicative ℤ, inferInstance, inferInstance, fun _ ↦ 1,
    isSoficCharacter_const_one (Multiplicative ℤ)⟩

/-- Non-tautology witness on a nontrivial group: `Multiplicative ℤ` carries a function that is not
a sofic character. -/
theorem exists_nontrivial_not_isSoficCharacter :
    ∃ (G : Type) (instG : Group G),
      Nontrivial G ∧ ∃ φ : G → ℂ, ¬ @IsSoficCharacter G instG φ :=
  ⟨Multiplicative ℤ, inferInstance, inferInstance, fun _ ↦ 2,
    not_isSoficCharacter_const_two (Multiplicative ℤ)⟩

/-- Free-group cover characterization of `PaperLib.Group.IsSoficCharacter`:
$\varphi : G \to \mathbb{C}$ is a sofic character if and only if for every free group $F$
(`IsFreeGroup F`) and every surjective homomorphism $\pi : F \to* G$, the pullback
$\varphi \circ \pi$ belongs to `closure (PaperLib.Group.permCharSet F)`. -/
theorem isSoficCharacter_iff_forall_freeGroup_surjective {G : Type u} [Group G] (φ : G → ℂ) :
    IsSoficCharacter φ ↔
      ∀ (F : Type u) [Group F] [IsFreeGroup F] (π : F →* G),
        Function.Surjective π → (φ ∘ π) ∈ closure (permCharSet F) := by
  constructor
  · rintro ⟨K, _, α, hα, hcl⟩ F _ _ π _
    choose s hs using fun b : IsFreeGroup.Generators F ↦ hα (π (IsFreeGroup.of b))
    let j : F →* K := IsFreeGroup.lift s
    have hcomp : α.comp j = π := IsFreeGroup.ext_hom fun b ↦ by simp [j, hs]
    have hpull : (φ ∘ π) = (φ ∘ α) ∘ j := by
      rw [← hcomp]
      rfl
    rw [hpull]
    exact comp_mem_closure_permCharSet j hcl
  · intro h
    exact ⟨FreeGroup G, inferInstance, FreeGroup.prod, FreeGroup.prod_surjective,
      h (FreeGroup G) FreeGroup.prod FreeGroup.prod_surjective⟩

/-- Pullback functoriality of `PaperLib.Group.IsSoficCharacter`: if $\varphi : G \to \mathbb{C}$ is
a sofic character and $\psi : H \to* G$ is any group homomorphism, then $\varphi \circ \psi$ is a
sofic character of $H$. -/
theorem IsSoficCharacter.comp_monoidHom {G : Type u} {H : Type v} [Group G] [Group H]
    {φ : G → ℂ} (hφ : IsSoficCharacter φ) (ψ : H →* G) :
    IsSoficCharacter (φ ∘ ψ) := by
  -- Step 1: restrict a free cover of `G` to `M = ψ.range` via the Nielsen–Schreier subgroup.
  let M : Subgroup G := ψ.range
  let πG : FreeGroup G →* G := FreeGroup.prod
  have hπG_surj : Function.Surjective πG := FreeGroup.prod_surjective
  have hFG : (φ ∘ πG) ∈ closure (permCharSet (FreeGroup G)) :=
    (isSoficCharacter_iff_forall_freeGroup_surjective φ).mp hφ
      (FreeGroup G) πG hπG_surj
  let F_M : Subgroup (FreeGroup G) := M.comap πG
  have hFM_mem : ∀ x : F_M, πG x.1 ∈ M := fun x ↦ x.2
  let πM : F_M →* M := (πG.comp F_M.subtype).codRestrict M hFM_mem
  have hπM_surj : Function.Surjective πM := by
    rintro ⟨g, hg⟩
    obtain ⟨w, rfl⟩ := hπG_surj g
    exact ⟨⟨w, hg⟩, rfl⟩
  have hcl_FM : ((φ ∘ M.subtype) ∘ πM) ∈ closure (permCharSet F_M) := by
    have heq : (φ ∘ M.subtype) ∘ πM = (φ ∘ πG) ∘ F_M.subtype := rfl
    rw [heq]
    exact comp_mem_closure_permCharSet F_M.subtype hFG
  -- Step 2: lift any free cover `FH ↠ H` through `M` using `q : H ↠ M` and `πM : F_M ↠ M`.
  have hsofic_M : IsSoficCharacter (φ ∘ M.subtype) :=
    ⟨F_M, inferInstance, πM, hπM_surj, hcl_FM⟩
  rw [isSoficCharacter_iff_forall_freeGroup_surjective]
  intro FH _ _ πH _
  let q : H →* M := ψ.rangeRestrict
  rcases hsofic_M with ⟨K, _, α, hα, hcl_K⟩
  choose s hs using fun b : IsFreeGroup.Generators FH ↦ hα ((q.comp πH) (IsFreeGroup.of b))
  let j : FH →* K := IsFreeGroup.lift s
  have hcomp : α.comp j = q.comp πH := IsFreeGroup.ext_hom fun b ↦ by simp [j, hs]
  have hpull : (φ ∘ ψ) ∘ πH = ((φ ∘ M.subtype) ∘ α) ∘ j := by
    ext x
    have hx : α (j x) = q (πH x) := DFunLike.congr_fun hcomp x
    simp only [Function.comp_apply, hx]
    rfl
  rw [hpull]
  exact comp_mem_closure_permCharSet j hcl_K

end SoficCharacters

section RegularCharacterCriterion

private lemma mem_closure_pi_iff_forall_finset {ι : Type*} {s : Set (ι → ℂ)} {φ : ι → ℂ} :
    φ ∈ closure s ↔ ∀ (W : Finset ι) {ε : ℝ}, 0 < ε → ∃ ψ ∈ s, ∀ w ∈ W, ‖ψ w - φ w‖ < ε := by
  rw [mem_closure_iff_nhds]
  constructor
  · intro h W ε hε
    have hmem : ((W : Set ι).pi fun w ↦ Metric.ball (φ w) ε) ∈ nhds φ :=
      set_pi_mem_nhds W.finite_toSet fun w _ ↦ Metric.ball_mem_nhds (φ w) hε
    obtain ⟨ψ, hψ_pi, hψ_s⟩ := h _ hmem
    refine ⟨ψ, hψ_s, fun w hw ↦ ?_⟩
    simpa [Metric.mem_ball, dist_eq_norm] using hψ_pi w hw
  · intro h U hU
    rw [nhds_pi, Filter.mem_pi'] at hU
    obtain ⟨W, t, ht, hsub⟩ := hU
    have hex : ∀ w : ι, ∃ r : ℝ, 0 < r ∧ Metric.ball (φ w) r ⊆ t w :=
      fun w ↦ Metric.mem_nhds_iff.mp (ht w)
    choose r hr_pos hr_sub using hex
    let ε : ℝ := (insert (1 : ℝ) (W.image r)).min' (Finset.insert_nonempty _ _)
    have hε_pos : 0 < ε := by
      rw [Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact one_pos
      · rcases Finset.mem_image.mp hy' with ⟨w, _, rfl⟩
        exact hr_pos w
    obtain ⟨ψ, hψ_s, hψ_ball⟩ := h W hε_pos
    refine ⟨ψ, hsub fun w hw ↦ hr_sub w ?_, hψ_s⟩
    rw [Metric.mem_ball, dist_eq_norm]
    exact (hψ_ball w hw).trans_le
      (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem r hw)))

private def evalWord {G : Type*} [Group G] (L : List (G × Bool)) : G :=
  (L.map fun p ↦ cond p.2 p.1 p.1⁻¹).prod

private lemma normHammingDist_freeGroupLift_le {G : Type*} [Group G] {S : Finset G} {c : ℝ}
    (hc_pos : 0 < c) {n : ℕ} {f : G → Equiv.Perm (Fin n)} (hf : IsSoficApprox S c f)
    (hf1 : f 1 = 1) (hinv_dist : ∀ u ∈ S, u⁻¹ ∈ S → (f u)⁻¹.normHammingDist (f u⁻¹) < c) :
    ∀ L : List (G × Bool),
      (∀ t ∈ L.tails, evalWord t ∈ S) →
      (∀ p ∈ L, p.1 ∈ S ∧ p.1⁻¹ ∈ S) →
      (FreeGroup.lift f (FreeGroup.mk L)).normHammingDist (f (evalWord L)) ≤
        2 * (L.length : ℝ) * c := by
  intro L htails hletters
  induction L with
  | nil =>
    have hmk_nil : FreeGroup.mk ([] : List (G × Bool)) = 1 := rfl
    have hev_nil : evalWord ([] : List (G × Bool)) = 1 := rfl
    rw [hmk_nil, map_one, hev_nil, hf1, Equiv.Perm.normHammingDist_self]
    simp
  | cons p tl ih =>
    have htl_tails : ∀ t ∈ tl.tails, evalWord t ∈ S := fun t ht ↦
      htails t (List.tails_cons p tl ▸ List.mem_cons_of_mem _ ht)
    have htl_letters : ∀ q ∈ tl, q.1 ∈ S ∧ q.1⁻¹ ∈ S :=
      fun q hq ↦ hletters q (List.mem_cons_of_mem p hq)
    have ih_bound := ih htl_tails htl_letters
    have hpS : p.1 ∈ S ∧ p.1⁻¹ ∈ S := hletters p List.mem_cons_self
    have htlS : evalWord tl ∈ S := htl_tails tl ((List.mem_tails _ _).mpr List.suffix_rfl)
    let g₀ : G := cond p.2 p.1 p.1⁻¹
    have hg₀S : g₀ ∈ S := by
      rcases p with ⟨x, b⟩
      cases b <;> [exact hpS.2; exact hpS.1]
    have hmk_cons : FreeGroup.mk (p :: tl) = FreeGroup.mk [p] * FreeGroup.mk tl := rfl
    have hev_cons : evalWord (p :: tl) = g₀ * evalWord tl := rfl
    have hρ_single_dist : (FreeGroup.lift f (FreeGroup.mk [p])).normHammingDist (f g₀) ≤ c := by
      rcases p with ⟨x, b⟩
      cases b
      · have hρ_false : FreeGroup.lift f (FreeGroup.mk [(x, false)]) = (f x)⁻¹ := by
          simp [FreeGroup.lift_mk]
        rw [hρ_false]
        exact (hinv_dist x hpS.1 hpS.2).le
      · have hρ_true : FreeGroup.lift f (FreeGroup.mk [(x, true)]) = f x := by
          simp [FreeGroup.lift_mk]
        rw [hρ_true]
        simp [g₀, hc_pos.le]
    have hmul_step : (f g₀ * f (evalWord tl)).normHammingDist (f (g₀ * evalWord tl)) ≤ c :=
      (hf.normHammingDist_lt hg₀S htlS).le
    rw [hmk_cons, map_mul, hev_cons]
    have htri₁ := Equiv.Perm.normHammingDist_triangle
      (FreeGroup.lift f (FreeGroup.mk [p]) * FreeGroup.lift f (FreeGroup.mk tl))
      (f g₀ * f (evalWord tl))
      (f (g₀ * evalWord tl))
    have htri₂ := Equiv.Perm.normHammingDist_mul_le_add
      (FreeGroup.lift f (FreeGroup.mk [p])) (FreeGroup.lift f (FreeGroup.mk tl))
      (f g₀) (f (evalWord tl))
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- If $G$ is sofic, then its Dirac regular trace `Group.diracIndicator G : G → ℂ` is a sofic
character. -/
theorem IsSofic.isSoficCharacter_diracIndicator {G : Type u} [Group G] (hG : IsSofic G) :
    IsSoficCharacter (diracIndicator G : G → ℂ) := by
  classical
  refine ⟨FreeGroup G, inferInstance, FreeGroup.prod, FreeGroup.prod_surjective, ?_⟩
  rw [mem_closure_pi_iff_forall_finset]
  intro W ε hε
  -- Step 1: choose word representatives on `W` and collect all letters and suffixes into `S`.
  choose word hword using fun w : FreeGroup G ↦ Quot.exists_rep w
  have heval_mk (L : List (G × Bool)) : FreeGroup.prod (FreeGroup.mk L) = evalWord L := rfl
  let lenFn : FreeGroup G → ℕ := fun w ↦ (word w).length
  let r : ℕ := (insert 0 (W.image lenFn)).max' (Finset.insert_nonempty _ _)
  have hr_len : ∀ w ∈ W, (word w).length ≤ r := fun w hw ↦
    Finset.le_max' (insert 0 (W.image lenFn)) (lenFn w)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem lenFn hw))
  let wordSet : List (G × Bool) → Finset G := fun L ↦
    insert 1 ((L.tails.toFinset.image evalWord) ∪ (L.toFinset.biUnion fun p ↦ {p.1, p.1⁻¹}))
  let S : Finset G := insert 1 (W.biUnion fun w ↦ wordSet (word w))
  -- Step 2: pick an `(S, c)`-sofic approximation `f` with `c = ε / (2r + 1)` and lift to `ρ`.
  let c : ℝ := ε / (2 * (r : ℝ) + 1)
  have hc_pos : 0 < c := by
    dsimp [c]
    positivity
  obtain ⟨n, f, hf⟩ := (isSofic_iff G).mp hG S hc_pos
  have hn : 0 < n := ((isSoficApprox_iff S c f).mp hf).1
  have hf1 : f 1 = 1 := ((isSoficApprox_iff S c f).mp hf).2.1
  have hffree : ∀ g ∈ S, g ≠ 1 → (f g).permTrace < c := ((isSoficApprox_iff S c f).mp hf).2.2.2
  let ρ : FreeGroup G →* Equiv.Perm (Fin n) := FreeGroup.lift f
  have hinv_dist : ∀ u ∈ S, u⁻¹ ∈ S → (f u)⁻¹.normHammingDist (f u⁻¹) < c := by
    intro u hu hu_inv
    have hmul_u := hf.normHammingDist_lt hu hu_inv
    rw [mul_inv_cancel, hf1] at hmul_u
    calc
      (f u)⁻¹.normHammingDist (f u⁻¹) =
          (f u * (f u)⁻¹).normHammingDist (f u * f u⁻¹) :=
        (Equiv.Perm.normHammingDist_mul_left (f u) _ _).symm
      _ = (f u * f u⁻¹).normHammingDist 1 := by
        rw [mul_inv_cancel, Equiv.Perm.normHammingDist_comm]
      _ < c := hmul_u
  -- Step 3: bound the trace error on `W` via `normHammingDist_freeGroupLift_le`.
  refine ⟨fun w ↦ ((ρ w).permTrace : ℂ), ⟨n, hn, ρ, rfl⟩, fun w hw ↦ ?_⟩
  have hmk_w : FreeGroup.mk (word w) = w := hword w
  have hw_tails : ∀ t ∈ (word w).tails, evalWord t ∈ S := fun t ht ↦
    Finset.mem_insert_of_mem <| Finset.mem_biUnion.mpr ⟨w, hw,
      Finset.mem_insert_of_mem <| Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr ht))⟩
  have hw_letters : ∀ p ∈ word w, p.1 ∈ S ∧ p.1⁻¹ ∈ S := fun p hp ↦
    ⟨Finset.mem_insert_of_mem <| Finset.mem_biUnion.mpr ⟨w, hw,
      Finset.mem_insert_of_mem <| Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨p, List.mem_toFinset.mpr hp, by simp⟩)⟩,
     Finset.mem_insert_of_mem <| Finset.mem_biUnion.mpr ⟨w, hw,
      Finset.mem_insert_of_mem <| Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨p, List.mem_toFinset.mpr hp, by simp⟩)⟩⟩
  have hd_le : (ρ w).normHammingDist (f (FreeGroup.prod w)) ≤ 2 * (r : ℝ) * c := by
    rw [← hmk_w, heval_mk]
    calc
      (ρ (FreeGroup.mk (word w))).normHammingDist (f (evalWord (word w))) ≤
          2 * ((word w).length : ℝ) * c :=
        normHammingDist_freeGroupLift_le hc_pos hf hf1 hinv_dist (word w) hw_tails hw_letters
      _ ≤ 2 * (r : ℝ) * c := by
        have hlen_le : ((word w).length : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr (hr_len w hw)
        nlinarith [hc_pos.le]
  have htr_diff : |(ρ w).permTrace - (f (FreeGroup.prod w)).permTrace| ≤ 2 * (r : ℝ) * c := by
    rw [Equiv.Perm.permTrace_def, Equiv.Perm.permTrace_def]
    have h1 := Equiv.Perm.normHammingDist_triangle (ρ w) (f (FreeGroup.prod w)) 1
    have h2 := Equiv.Perm.normHammingDist_triangle (f (FreeGroup.prod w)) (ρ w) 1
    rw [Equiv.Perm.normHammingDist_comm (f (FreeGroup.prod w)) (ρ w)] at h2
    rw [abs_le]
    constructor <;> linarith
  have hc_def : (2 * (r : ℝ) + 1) * c = ε := by
    dsimp [c]
    have hpos_den : (2 * (r : ℝ) + 1) ≠ 0 := by positivity
    exact mul_div_cancel₀ ε hpos_den
  by_cases hπw : FreeGroup.prod w = 1
  · simp only [Function.comp_apply, hπw, diracIndicator_one]
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [hπw, hf1, Equiv.Perm.permTrace_one] at htr_diff
    linarith
  · simp only [Function.comp_apply, diracIndicator_of_ne_one hπw, sub_zero, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Equiv.Perm.permTrace_nonneg _)]
    have hπw_S : FreeGroup.prod w ∈ S := by
      rw [← hmk_w, heval_mk]
      exact hw_tails (word w) ((List.mem_tails _ _).mpr List.suffix_rfl)
    have hf_lt : (f (FreeGroup.prod w)).permTrace < c := hffree _ hπw_S hπw
    have hle := (le_abs_self _).trans htr_diff
    linarith

/-- If the Dirac regular trace `Group.diracIndicator G : G → ℂ` of a group $G$ is a sofic
character, then $G$ is sofic. -/
theorem isSofic_of_isSoficCharacter_diracIndicator {G : Type u} [Group G]
    (hchar : IsSoficCharacter (diracIndicator G : G → ℂ)) :
    IsSofic G := by
  classical
  have hcl : ((diracIndicator G : G → ℂ) ∘ FreeGroup.prod) ∈
      closure (permCharSet (FreeGroup G)) :=
    (isSoficCharacter_iff_forall_freeGroup_surjective _).mp hchar
      (FreeGroup G) FreeGroup.prod FreeGroup.prod_surjective
  rw [mem_closure_pi_iff_forall_finset] at hcl
  rw [isSofic_iff]
  intro W ε hε
  -- Step 1: lift `G` to `FreeGroup G` via the section `s` with `s 1 = 1` and `s g = [g]`.
  let s : G → FreeGroup G := fun g ↦ if g = 1 then 1 else FreeGroup.of g
  have hs1 : s 1 = 1 := by simp [s]
  have hπs (g : G) : FreeGroup.prod (s g) = g := by
    dsimp [s]
    split_ifs with hg
    · simp [hg]
    · simp
  -- Step 2: approximate `diracIndicator G ∘ FreeGroup.prod` within `ε` on the finite test set `U`.
  let U : Finset (FreeGroup G) :=
    ((W.erase 1).image s) ∪
      (W.biUnion fun g ↦ W.image fun h ↦ (s (g * h))⁻¹ * (s g * s h))
  obtain ⟨_, ⟨n, hn, ρ, rfl⟩, hball⟩ := hcl U hε
  refine ⟨n, fun g ↦ ρ (s g), ?_⟩
  rw [isSoficApprox_iff]
  refine ⟨hn, by simp [hs1], ?_, ?_⟩
  · intro g hg h hh
    let u : FreeGroup G := (s (g * h))⁻¹ * (s g * s h)
    have hu_mem : u ∈ U :=
      Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨g, hg, Finset.mem_image_of_mem _ hh⟩)
    have hπu : FreeGroup.prod u = 1 := by
      simp [u, hπs]
    have hlt := hball u hu_mem
    simp only [Function.comp_apply, hπu, diracIndicator_one, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hlt
    have h1_sub : 1 - (ρ u).permTrace < ε := by
      linarith [(abs_lt.mp hlt).1]
    have htr_conj : ((ρ (s g) * ρ (s h))⁻¹ * ρ (s (g * h))).permTrace = (ρ u).permTrace := by
      have hρu : (ρ u)⁻¹ = (ρ (s g) * ρ (s h))⁻¹ * ρ (s (g * h)) := by
        simp [u, mul_inv_rev]
      rw [← hρu, Equiv.Perm.permTrace_inv]
    rwa [htr_conj]
  · intro g hg hne
    have hsg_mem : s g ∈ U :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem s (Finset.mem_erase.mpr ⟨hne, hg⟩))
    have hlt := hball (s g) hsg_mem
    simp only [Function.comp_apply, hπs, diracIndicator_of_ne_one hne, sub_zero,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Equiv.Perm.permTrace_nonneg _)] at hlt
    exact hlt

/-- **Regular-character characterization of sofic groups**: a group $G$ is sofic if and only if its
Dirac regular trace `Group.diracIndicator G : G → ℂ` is a sofic character. -/
theorem isSofic_iff_isSoficCharacter_diracIndicator (G : Type u) [Group G] :
    IsSofic G ↔ IsSoficCharacter (diracIndicator G : G → ℂ) :=
  ⟨IsSofic.isSoficCharacter_diracIndicator, isSofic_of_isSoficCharacter_diracIndicator⟩

/-- Equivalent characterization of `Group.IsSofic` via exact permutation characters on free group
covers: $G$ is sofic if and only if for every free group $F$ (`IsFreeGroup F`) and every surjective
homomorphism $\pi : F \to* G$, `(Group.diracIndicator G : G → ℂ) ∘ π` belongs to
`closure (PaperLib.Group.permCharSet F)`. -/
theorem isSofic_iff_forall_freeGroup_diracIndicator_mem_closure_permCharSet
    (G : Type u) [Group G] :
    IsSofic G ↔
      ∀ (F : Type u) [Group F] [IsFreeGroup F] (π : F →* G),
        Function.Surjective π →
          ((diracIndicator G : G → ℂ) ∘ π) ∈ closure (permCharSet F) :=
  (isSofic_iff_isSoficCharacter_diracIndicator G).trans
    (isSoficCharacter_iff_forall_freeGroup_surjective (diracIndicator G : G → ℂ))

/-- Equivalent characterization of `Group.IsSofic` via finite-index coset fixed-point traces on
free group covers: $G$ is sofic if and only if for every free group $F$ (`IsFreeGroup F`) and every
surjective homomorphism $\pi : F \to* G$, `(Group.diracIndicator G : G → ℂ) ∘ π` belongs to
`closure (convexHull ℝ (PaperLib.Group.cosetCharSet F))`. -/
theorem isSofic_iff_forall_freeGroup_diracIndicator_mem_closure_convexHull
    (G : Type u) [Group G] :
    IsSofic G ↔
      ∀ (F : Type u) [Group F] [IsFreeGroup F] (π : F →* G),
        Function.Surjective π →
          ((diracIndicator G : G → ℂ) ∘ π) ∈ closure (convexHull ℝ (cosetCharSet F)) := by
  rw [isSofic_iff_forall_freeGroup_diracIndicator_mem_closure_permCharSet]
  simp_rw [closure_convexHull_cosetCharSet_eq_closure_permCharSet]

end RegularCharacterCriterion

end PaperLib.Group
