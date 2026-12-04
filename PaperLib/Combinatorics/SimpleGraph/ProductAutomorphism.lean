module

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.SimpleGraph.CycleFactorization
public import PaperLib.Combinatorics.SimpleGraph.Distinguishing
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import Mathlib.Algebra.Order.Group.End
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

/-!
# Automorphism Groups of Disjoint Copies and Graph Products, and Spectral Rigidity

This module develops the automorphism-group theory of disjoint graph copies and the three classical
binary graph products (`SimpleGraph.tensorProd`, `SimpleGraph.boxProd`, and `SimpleGraph.lexProd`):

1. **Disjoint copies and wreath products**: `disjointCopies ι X := (⊥ : SimpleGraph ι) □ X`
   embeds `TauCeti.WreathProduct (X ≃g X) ι` into `Aut(disjointCopies ι X)` unconditionally, with
   injectivity for `[Nonempty V]` and full group isomorphism
   `disjointCopiesAutMulEquiv : TauCeti.WreathProduct (X ≃g X) ι ≃* Aut(disjointCopies ι X)`
   whenever `X.Connected`.
2. **Canonical product embeddings and `K₂` sharpness witnesses**: canonical group homomorphisms
   `(G ≃g G) × (H ≃g H) →* Aut(G.tensorProd H)`, `(G ≃g G) × (H ≃g H) →* Aut(G □ H)`, and
   `LexWreathAut G H →* Aut(G.lexProd H)` (plus the bridge `LexWreathAut G H ≃*
   TauCeti.PermSubgroupWreathProduct (H ≃g H) V G.autPermSubgroup`), injectivity under nonemptiness,
   and explicit non-surjectivity counterexamples on `⊤ : SimpleGraph (Fin 2)` ($K_2$).
3. **Spectral rigidity under standard Lean axioms**: using Hermitian orthonormal eigenbases of real
   adjacency matrices and maximum-principle uniqueness of the constant Perron–Frobenius eigenvector
   on connected regular graphs, we prove full automorphism rigidity (`≃*`) for `G □ H` (disjoint
   nonzero eigenvalue differences), `G.tensorProd H` (`0 ∉ Spec` and disjoint non-unit eigenvalue
   ratios), and `G.lexProd H` (`{d_H - μ | μ ∈ Spec(H) \ {d_H}} ∩ {-|W| · λ | λ ∈ Spec(G)} = ∅`).

## Main declarations

* `SimpleGraph.disjointCopiesWreathHom`,
  `SimpleGraph.disjointCopiesWreathHom_injective`, `SimpleGraph.disjointCopiesAutMulEquiv`.
* `SimpleGraph.tensorProdAutHom`, `SimpleGraph.tensorProdAutHom_injective`,
  `SimpleGraph.boxProdAutHom`, `SimpleGraph.boxProdAutHom_injective`,
  `SimpleGraph.autArrowMulAut`, `SimpleGraph.LexWreathAut`, `SimpleGraph.lexProdWreathHom`,
  `SimpleGraph.lexProdWreathHom_injective`,
  `SimpleGraph.lexWreathAutMulEquivPermSubgroupWreath`.
* `SimpleGraph.not_surjective_tensorProdAutHom_completeGraph_fin2`,
  `SimpleGraph.not_surjective_boxProdAutHom_completeGraph_fin2`,
  `SimpleGraph.not_surjective_lexProdWreathHom_completeGraph_fin2`.
* `SimpleGraph.boxProdAutMulEquivOfSpectralDisjoint`,
  `SimpleGraph.tensorProdAutMulEquivOfSpectralDisjoint`,
  `SimpleGraph.lexProdAutMulEquivOfSpectralDisjoint`.
-/

public section

namespace SimpleGraph

/-! ### 1. Disjoint Copies and Wreath Product Automorphisms -/

section DisjointCopies

variable {ι V : Type*}

private lemma disjointCopies_reachable_eq_fst {X : SimpleGraph V} {p q : ι × V}
    (hr : (disjointCopies ι X).Reachable p q) : p.1 = q.1 := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => rfl
  | @cons a b c hab _ ih => exact (disjointCopies_adj.mp hab).1.trans ih

private lemma disjointCopies_reachable_of_connected {X : SimpleGraph V} (hX : X.Connected)
    (i : ι) (u v : V) : (disjointCopies ι X).Reachable (i, u) (i, v) := by
  obtain ⟨w⟩ := hX.preconnected u v
  induction w with
  | nil => exact Reachable.refl _
  | @cons a b c hab _ ih =>
      exact (Adj.reachable
        (disjointCopies_adj (G := X) (p := (i, a)) (q := (i, b)).mpr ⟨rfl, hab⟩)).trans ih

/-- Canonical group homomorphism `TauCeti.WreathProduct (X ≃g X) ι →* Aut(disjointCopies ι X)`
sending `(f, σ)` to `(i, v) ↦ (σ i, f (σ i) v)`. -/
def disjointCopiesWreathHom (ι : Type*) (X : SimpleGraph V) :
    TauCeti.WreathProduct (X ≃g X) ι →* (disjointCopies ι X ≃g disjointCopies ι X) where
  toFun w :=
    { toFun := fun p ↦ (w.right p.1, w.left (w.right p.1) p.2)
      invFun := fun q ↦ (w.right.symm q.1, (w.left q.1).symm q.2)
      left_inv := fun ⟨i, v⟩ ↦ by simp
      right_inv := fun ⟨j, u⟩ ↦ by
        ext
        · exact w.right.apply_symm_apply j
        · dsimp only
          rw [w.right.apply_symm_apply j, (w.left j).apply_symm_apply u]
      map_rel_iff' := fun {p q} ↦ by
        rcases p with ⟨i, u⟩
        rcases q with ⟨j, v⟩
        change (disjointCopies ι X).Adj (w.right i, w.left (w.right i) u)
            (w.right j, w.left (w.right j) v) ↔
          (disjointCopies ι X).Adj (i, u) (j, v)
        rw [disjointCopies_adj, disjointCopies_adj, w.right.injective.eq_iff]
        refine and_congr_right fun hij ↦ ?_
        subst hij
        exact (w.left (w.right i)).map_adj_iff }
  map_one' := RelIso.ext fun ⟨_, _⟩ ↦ rfl
  map_mul' w₁ w₂ := RelIso.ext fun ⟨i, v⟩ ↦ by
    apply Prod.ext
    · rfl
    · change (w₁ * w₂).left ((w₁.right * w₂.right) i) v =
        w₁.left (w₁.right (w₂.right i)) (w₂.left (w₂.right i) v)
      rw [TauCeti.PermutationWreathProduct.mul_left, Equiv.Perm.mul_apply, RelIso.mul_apply]
      have hsmul : w₁.right⁻¹ • w₁.right (w₂.right i) = w₂.right i :=
        inv_smul_smul w₁.right (w₂.right i)
      rw [hsmul]

@[simp, grind =]
theorem disjointCopiesWreathHom_apply (X : SimpleGraph V)
    (w : TauCeti.WreathProduct (X ≃g X) ι) (p : ι × V) :
    disjointCopiesWreathHom ι X w p = (w.right p.1, w.left (w.right p.1) p.2) := by rfl

/-- When `V` is nonempty, `SimpleGraph.disjointCopiesWreathHom ι X` is injective. -/
theorem disjointCopiesWreathHom_injective [Nonempty V] (ι : Type*) (X : SimpleGraph V) :
    Function.Injective (disjointCopiesWreathHom ι X) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  intro w₁ w₂ h
  have hσ : w₁.right = w₂.right := Equiv.ext fun i ↦
    congrArg Prod.fst (DFunLike.congr_fun h (i, v₀))
  refine SemidirectProduct.ext ?_ hσ
  funext j
  refine RelIso.ext fun v ↦ ?_
  have hj := congrArg Prod.snd (DFunLike.congr_fun h (w₁.right.symm j, v))
  rw [disjointCopiesWreathHom_apply, disjointCopiesWreathHom_apply] at hj
  dsimp only at hj
  rw [hσ, w₂.right.apply_symm_apply j] at hj
  exact hj

/-- When `X` is connected, `Aut(disjointCopies ι X)` is canonically isomorphic to the wreath
product `TauCeti.WreathProduct (X ≃g X) ι = (ι → (X ≃g X)) ⋊ Equiv.Perm ι`. -/
noncomputable def disjointCopiesAutMulEquiv (ι : Type*) {X : SimpleGraph V} (hX : X.Connected) :
    TauCeti.WreathProduct (X ≃g X) ι ≃* (disjointCopies ι X ≃g disjointCopies ι X) := by
  have _ : Nonempty V := hX.nonempty
  refine MulEquiv.ofBijective (disjointCopiesWreathHom ι X)
    ⟨disjointCopiesWreathHom_injective ι X, fun α ↦ ?_⟩
  obtain ⟨v₀⟩ := hX.nonempty
  have hconst : ∀ (β : disjointCopies ι X ≃g disjointCopies ι X) (i : ι) (v : V),
      (β (i, v)).1 = (β (i, v₀)).1 := fun β i v ↦ by
    have hreach : (disjointCopies ι X).Reachable (i, v) (i, v₀) :=
      disjointCopies_reachable_of_connected hX i v v₀
    obtain ⟨p⟩ := hreach
    exact disjointCopies_reachable_eq_fst ⟨p.map β.toHom⟩
  let σ : Equiv.Perm ι :=
    { toFun := fun i ↦ (α (i, v₀)).1
      invFun := fun j ↦ (α.symm (j, v₀)).1
      left_inv := fun i ↦ by
        have h1 : (α.symm (α (i, v₀))).1 = i := by simp
        have h2 : (α.symm ((α (i, v₀)).1, (α (i, v₀)).2)).1 =
            (α.symm ((α (i, v₀)).1, v₀)).1 := hconst α.symm (α (i, v₀)).1 (α (i, v₀)).2
        exact h2.symm.trans h1
      right_inv := fun j ↦ by
        have h1 : (α (α.symm (j, v₀))).1 = j := by simp
        have h2 : (α ((α.symm (j, v₀)).1, (α.symm (j, v₀)).2)).1 =
            (α ((α.symm (j, v₀)).1, v₀)).1 := hconst α (α.symm (j, v₀)).1 (α.symm (j, v₀)).2
        exact h2.symm.trans h1 }
  have hα_fst : ∀ (i : ι) (v : V), (α (i, v)).1 = σ i := hconst α
  have hsymm_fst : ∀ (j : ι) (u : V), (α.symm (j, u)).1 = σ.symm j := hconst α.symm
  let f : ι → (X ≃g X) := fun j ↦
    { toFun := fun v ↦ (α (σ.symm j, v)).2
      invFun := fun u ↦ (α.symm (j, u)).2
      left_inv := fun v ↦ by
        have hpair : α (σ.symm j, v) = (j, (α (σ.symm j, v)).2) :=
          Prod.ext ((hα_fst (σ.symm j) v).trans (σ.apply_symm_apply j)) rfl
        have h := congrArg Prod.snd (α.symm_apply_apply (σ.symm j, v))
        rwa [hpair] at h
      right_inv := fun u ↦ by
        have hpair : α.symm (j, u) = (σ.symm j, (α.symm (j, u)).2) :=
          Prod.ext (hsymm_fst j u) rfl
        have h := congrArg Prod.snd (α.apply_symm_apply (j, u))
        rwa [hpair] at h
      map_rel_iff' := fun {u v} ↦ by
        have hp₁ : α (σ.symm j, u) = (j, (α (σ.symm j, u)).2) :=
          Prod.ext ((hα_fst (σ.symm j) u).trans (σ.apply_symm_apply j)) rfl
        have hp₂ : α (σ.symm j, v) = (j, (α (σ.symm j, v)).2) :=
          Prod.ext ((hα_fst (σ.symm j) v).trans (σ.apply_symm_apply j)) rfl
        have hadj := @RelIso.map_rel_iff' _ _ _ _ α (σ.symm j, u) (σ.symm j, v)
        change (disjointCopies ι X).Adj (α (σ.symm j, u)) (α (σ.symm j, v)) ↔
          (disjointCopies ι X).Adj (σ.symm j, u) (σ.symm j, v) at hadj
        rw [hp₁, hp₂, disjointCopies_adj, disjointCopies_adj] at hadj
        simpa using hadj }
  refine ⟨⟨f, σ⟩, RelIso.ext fun ⟨i, v⟩ ↦ Prod.ext (hα_fst i v).symm ?_⟩
  change (α (σ.symm (σ i), v)).2 = (α (i, v)).2
  rw [σ.symm_apply_apply]

end DisjointCopies

/-! ### 2. Canonical Product Automorphism Embeddings and `K₂` Sharpness -/

section ProductEmbeddings

variable {V W : Type*}

/-- Canonical group homomorphism `(G ≃g G) × (H ≃g H) →* (G.tensorProd H ≃g G.tensorProd H)`. -/
def tensorProdAutHom (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ≃g G) × (H ≃g H) →* (G.tensorProd H ≃g G.tensorProd H) where
  toFun p :=
    { toEquiv := p.1.toEquiv.prodCongr p.2.toEquiv
      map_rel_iff' := fun {x y} ↦ by
        change G.Adj (p.1 x.1) (p.1 y.1) ∧ H.Adj (p.2 x.2) (p.2 y.2) ↔
          G.Adj x.1 y.1 ∧ H.Adj x.2 y.2
        rw [p.1.map_adj_iff, p.2.map_adj_iff] }
  map_one' := RelIso.ext fun ⟨_, _⟩ ↦ rfl
  map_mul' _ _ := RelIso.ext fun ⟨_, _⟩ ↦ rfl

@[simp, grind =]
theorem tensorProdAutHom_apply (G : SimpleGraph V) (H : SimpleGraph W)
    (p : (G ≃g G) × (H ≃g H)) (x : V × W) :
    tensorProdAutHom G H p x = (p.1 x.1, p.2 x.2) := by rfl

/-- When both vertex types are nonempty, `SimpleGraph.tensorProdAutHom G H` is injective. -/
theorem tensorProdAutHom_injective [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    Function.Injective (tensorProdAutHom G H) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w₀⟩ := ‹Nonempty W›
  rintro ⟨α₁, β₁⟩ ⟨α₂, β₂⟩ h
  refine Prod.ext (RelIso.ext fun v ↦ ?_) (RelIso.ext fun w ↦ ?_)
  · exact congrArg Prod.fst (DFunLike.congr_fun h (v, w₀))
  · exact congrArg Prod.snd (DFunLike.congr_fun h (v₀, w))

/-- Canonical group homomorphism `(G ≃g G) × (H ≃g H) →* (G □ H ≃g G □ H)`. -/
def boxProdAutHom (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ≃g G) × (H ≃g H) →* (G □ H ≃g G □ H) where
  toFun p :=
    { toEquiv := p.1.toEquiv.prodCongr p.2.toEquiv
      map_rel_iff' := fun {x y} ↦ by
        change (G.Adj (p.1 x.1) (p.1 y.1) ∧ p.2 x.2 = p.2 y.2) ∨
            (H.Adj (p.2 x.2) (p.2 y.2) ∧ p.1 x.1 = p.1 y.1) ↔
          (G.Adj x.1 y.1 ∧ x.2 = y.2) ∨ (H.Adj x.2 y.2 ∧ x.1 = y.1)
        rw [p.1.map_adj_iff, p.2.map_adj_iff, p.1.injective.eq_iff, p.2.injective.eq_iff] }
  map_one' := RelIso.ext fun ⟨_, _⟩ ↦ rfl
  map_mul' _ _ := RelIso.ext fun ⟨_, _⟩ ↦ rfl

@[simp, grind =]
theorem boxProdAutHom_apply (G : SimpleGraph V) (H : SimpleGraph W)
    (p : (G ≃g G) × (H ≃g H)) (x : V × W) :
    boxProdAutHom G H p x = (p.1 x.1, p.2 x.2) := by rfl

/-- When both vertex types are nonempty, `SimpleGraph.boxProdAutHom G H` is injective. -/
theorem boxProdAutHom_injective [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    Function.Injective (boxProdAutHom G H) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨w₀⟩ := ‹Nonempty W›
  rintro ⟨α₁, β₁⟩ ⟨α₂, β₂⟩ h
  refine Prod.ext (RelIso.ext fun v ↦ ?_) (RelIso.ext fun w ↦ ?_)
  · exact congrArg Prod.fst (DFunLike.congr_fun h (v, w₀))
  · exact congrArg Prod.snd (DFunLike.congr_fun h (v₀, w))

/-- Action of `G ≃g G` by precomposition with inverses on arrow groups `V → D`. -/
def autArrowMulAut (G : SimpleGraph V) (D : Type*) [Group D] :
    (G ≃g G) →* MulAut (V → D) where
  toFun α :=
    { toFun := fun f v ↦ f (α.symm v)
      invFun := fun f v ↦ f (α v)
      left_inv := fun f ↦ funext fun v ↦ by simp
      right_inv := fun f ↦ funext fun v ↦ by simp
      map_mul' := fun _ _ ↦ rfl }
  map_one' := MulEquiv.ext fun _ ↦ rfl
  map_mul' _ _ := MulEquiv.ext fun _ ↦ rfl

/-- The wreath-type semidirect product `(V → (H ≃g H)) ⋊ (G ≃g G)` acting on `G.lexProd H`. -/
abbrev LexWreathAut (G : SimpleGraph V) (H : SimpleGraph W) :=
  (V → (H ≃g H)) ⋊[autArrowMulAut G (H ≃g H)] (G ≃g G)

/-- Canonical group isomorphism `LexWreathAut G H ≃* TauCeti.PermSubgroupWreathProduct` bridging
`LexWreathAut` to TauCeti's permutation wreath product. -/
def lexWreathAutMulEquivPermSubgroupWreath (G : SimpleGraph V) (H : SimpleGraph W) :
    LexWreathAut G H ≃* TauCeti.PermSubgroupWreathProduct (H ≃g H) V G.autPermSubgroup where
  toFun w := ⟨w.left, ⟨w.right.toEquiv, G.mem_autPermSubgroup_iff_map_adj.mpr
    fun _ _ ↦ w.right.map_adj_iff⟩⟩
  invFun w := ⟨w.left, ⟨w.right.1, fun {u v} ↦
    (G.mem_autPermSubgroup_iff_map_adj.mp w.right.2) u v⟩⟩
  left_inv _ := SemidirectProduct.ext rfl (RelIso.ext fun _ ↦ rfl)
  right_inv _ := SemidirectProduct.ext rfl (Subtype.ext rfl)
  map_mul' _ _ := SemidirectProduct.ext (funext fun _ ↦ rfl) (Subtype.ext rfl)

/-- Canonical wreath homomorphism `LexWreathAut G H →* (G.lexProd H ≃g G.lexProd H)` sending
`(f, σ)` to `(u, w) ↦ (σ u, f (σ u) w)`. -/
def lexProdWreathHom (G : SimpleGraph V) (H : SimpleGraph W) :
    LexWreathAut G H →* (G.lexProd H ≃g G.lexProd H) where
  toFun x :=
    { toFun := fun p ↦ (x.right p.1, x.left (x.right p.1) p.2)
      invFun := fun q ↦ (x.right.symm q.1, (x.left q.1).symm q.2)
      left_inv := fun ⟨u, w⟩ ↦ by simp
      right_inv := fun ⟨v, z⟩ ↦ by
        ext
        · exact x.right.apply_symm_apply v
        · dsimp only
          rw [x.right.apply_symm_apply v, (x.left v).apply_symm_apply z]
      map_rel_iff' := fun {p q} ↦ by
        rcases p with ⟨u₁, w₁⟩
        rcases q with ⟨u₂, w₂⟩
        change G.Adj (x.right u₁) (x.right u₂) ∨
            (x.right u₁ = x.right u₂ ∧ H.Adj (x.left (x.right u₁) w₁) (x.left (x.right u₂) w₂)) ↔
          G.Adj u₁ u₂ ∨ (u₁ = u₂ ∧ H.Adj w₁ w₂)
        rw [x.right.map_adj_iff, x.right.injective.eq_iff]
        refine or_congr_right (and_congr_right fun hu ↦ ?_)
        subst hu
        exact (x.left (x.right u₁)).map_adj_iff }
  map_one' := RelIso.ext fun ⟨_, _⟩ ↦ rfl
  map_mul' x₁ x₂ := RelIso.ext fun ⟨u, w⟩ ↦ by
    apply Prod.ext
    · rfl
    · change (x₁.left (x₁.right (x₂.right u)) *
        x₂.left (x₁.right.symm (x₁.right (x₂.right u)))) w =
        x₁.left (x₁.right (x₂.right u)) (x₂.left (x₂.right u) w)
      rw [x₁.right.symm_apply_apply, RelIso.mul_apply]

@[simp, grind =]
theorem lexProdWreathHom_apply (G : SimpleGraph V) (H : SimpleGraph W)
    (x : LexWreathAut G H) (p : V × W) :
    lexProdWreathHom G H x p = (x.right p.1, x.left (x.right p.1) p.2) := by rfl

/-- When the fiber vertex type `W` is nonempty, `SimpleGraph.lexProdWreathHom G H` is injective. -/
theorem lexProdWreathHom_injective [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W) :
    Function.Injective (lexProdWreathHom G H) := by
  obtain ⟨w₀⟩ := ‹Nonempty W›
  intro x₁ x₂ h
  have hσ : x₁.right = x₂.right := RelIso.ext fun u ↦
    congrArg Prod.fst (DFunLike.congr_fun h (u, w₀))
  refine SemidirectProduct.ext ?_ hσ
  funext v
  refine RelIso.ext fun w ↦ ?_
  have hv := congrArg Prod.snd (DFunLike.congr_fun h (x₁.right.symm v, w))
  rw [lexProdWreathHom_apply, lexProdWreathHom_apply] at hv
  dsimp only at hv
  rw [hσ, x₂.right.apply_symm_apply v] at hv
  exact hv

/-- Sharpness on `K₂ = (⊤ : SimpleGraph (Fin 2))`: `tensorProdAutHom K₂ K₂` is not surjective
(coordinate swap `(u, w) ↦ (w, u)` is an automorphism outside its range). -/
theorem not_surjective_tensorProdAutHom_completeGraph_fin2 :
    ¬ Function.Surjective
      (tensorProdAutHom (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2))) := by
  intro hsurj
  let swapIso : (⊤ : SimpleGraph (Fin 2)).tensorProd (⊤ : SimpleGraph (Fin 2)) ≃g
      (⊤ : SimpleGraph (Fin 2)).tensorProd (⊤ : SimpleGraph (Fin 2)) :=
    { toEquiv := Equiv.prodComm (Fin 2) (Fin 2)
      map_rel_iff' := fun {x y} ↦ by
        change (x.2 ≠ y.2 ∧ x.1 ≠ y.1) ↔ (x.1 ≠ y.1 ∧ x.2 ≠ y.2)
        exact and_comm }
  obtain ⟨⟨α, β⟩, hαβ⟩ := hsurj swapIso
  have h00 := DFunLike.congr_fun hαβ (0, 0)
  have hα0 : α 0 = 0 := congrArg Prod.fst h00
  have h01 := congrArg Prod.fst (DFunLike.congr_fun hαβ (0, 1))
  change α 0 = 1 at h01
  exact absurd (hα0.symm.trans h01) (by decide)

/-- Sharpness on `K₂ = (⊤ : SimpleGraph (Fin 2))`: `boxProdAutHom K₂ K₂` is not surjective
(coordinate swap `(u, w) ↦ (w, u)` is an automorphism outside its range). -/
theorem not_surjective_boxProdAutHom_completeGraph_fin2 :
    ¬ Function.Surjective
      (boxProdAutHom (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2))) := by
  intro hsurj
  let swapIso : ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))) ≃g
      ((⊤ : SimpleGraph (Fin 2)) □ (⊤ : SimpleGraph (Fin 2))) :=
    { toEquiv := Equiv.prodComm (Fin 2) (Fin 2)
      map_rel_iff' := fun {x y} ↦ by
        change (x.2 ≠ y.2 ∧ x.1 = y.1) ∨ (x.1 ≠ y.1 ∧ x.2 = y.2) ↔
          (x.1 ≠ y.1 ∧ x.2 = y.2) ∨ (x.2 ≠ y.2 ∧ x.1 = y.1)
        exact or_comm }
  obtain ⟨⟨α, β⟩, hαβ⟩ := hsurj swapIso
  have h00 := DFunLike.congr_fun hαβ (0, 0)
  have hα0 : α 0 = 0 := congrArg Prod.fst h00
  have h01 := congrArg Prod.fst (DFunLike.congr_fun hαβ (0, 1))
  change α 0 = 1 at h01
  exact absurd (hα0.symm.trans h01) (by decide)

/-- Sharpness on `K₂ = (⊤ : SimpleGraph (Fin 2))`: `lexProdWreathHom K₂ K₂` is not surjective
(`K₂.lexProd K₂ = K₄` admits the transposition swapping `(0, 0)` and `(1, 0)` while fixing `(0, 1)`,
which splits a fiber). -/
theorem not_surjective_lexProdWreathHom_completeGraph_fin2 :
    ¬ Function.Surjective
      (lexProdWreathHom (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 2))) := by
  intro hsurj
  let τ : Equiv.Perm (Fin 2 × Fin 2) := Equiv.swap (0, 0) (1, 0)
  let swap00_10 : ((⊤ : SimpleGraph (Fin 2)).lexProd (⊤ : SimpleGraph (Fin 2))) ≃g
      ((⊤ : SimpleGraph (Fin 2)).lexProd (⊤ : SimpleGraph (Fin 2))) :=
    { toEquiv := τ
      map_rel_iff' := fun {x y} ↦ by
        rw [top_lexProd_top]
        change τ x ≠ τ y ↔ x ≠ y
        exact τ.injective.ne_iff }
  obtain ⟨w, hw⟩ := hsurj swap00_10
  have h1 := congrArg Prod.fst (DFunLike.congr_fun hw (0, 0))
  have h2 := congrArg Prod.fst (DFunLike.congr_fun hw (0, 1))
  change w.right 0 = (τ (0, 0)).1 at h1
  change w.right 0 = (τ (0, 1)).1 at h2
  have hτ1 : (τ (0, 0)).1 = 1 := by decide
  have hτ2 : (τ (0, 1)).1 = 0 := by decide
  exact absurd ((h2.trans hτ2).symm.trans (h1.trans hτ1)) (by decide)

end ProductEmbeddings

/-! ### 3. Spectral Rigidity of Cartesian, Direct, and Lexicographic Products -/

section SpectralRigidity

open scoped Matrix

private lemma adjMatrix_mulVec_apply_ite {U : Type*} [Fintype U]
    (X : SimpleGraph U) [DecidableRel X.Adj] (f : U → ℝ) (u : U) :
    ((X.adjMatrix ℝ) *ᵥ f) u = ∑ w : U, if X.Adj u w then f w else 0 := by
  simp [Matrix.mulVec, dotProduct, adjMatrix_apply]

private lemma adjMatrix_mulVec_apply_sum_filter {U : Type*} [Fintype U]
    (X : SimpleGraph U) [DecidableRel X.Adj] (f : U → ℝ) (u : U) :
    ((X.adjMatrix ℝ) *ᵥ f) u = ∑ w ∈ Finset.univ.filter (X.Adj u), f w := by
  simp [Matrix.mulVec, dotProduct, adjMatrix_apply, Finset.sum_filter]

private lemma card_filter_adj_eq_of_isRegularOfDegree {U : Type*} [Fintype U]
    {X : SimpleGraph U} [DecidableRel X.Adj] {d : ℕ} (hreg : X.IsRegularOfDegree d) (u : U) :
    (Finset.univ.filter (X.Adj u)).card = d := by
  have h : Finset.univ.filter (X.Adj u) = X.neighborFinset u := by
    ext v
    simp [mem_neighborFinset]
  rw [h, X.card_neighborFinset_eq_degree, hreg.degree_eq u]

private lemma adjMatrix_mulVec_const_of_isRegularOfDegree {U : Type*} [Fintype U]
    {X : SimpleGraph U} [DecidableRel X.Adj] {d : ℕ} (hreg : X.IsRegularOfDegree d) :
    (X.adjMatrix ℝ) *ᵥ (fun _ : U ↦ (1 : ℝ)) = (d : ℝ) • (fun _ : U ↦ (1 : ℝ)) := by
  ext u
  rw [adjMatrix_mulVec_apply_sum_filter, Pi.smul_apply, smul_eq_mul, mul_one,
    Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_adj_eq_of_isRegularOfDegree hreg u]

private lemma eq_const_of_connected_regular_eigenvector {U : Type*} [Fintype U]
    {X : SimpleGraph U} [DecidableRel X.Adj] {d : ℕ}
    (hconn : X.Connected) (hreg : X.IsRegularOfDegree d) {f : U → ℝ}
    (hf : (X.adjMatrix ℝ) *ᵥ f = (d : ℝ) • f) :
    ∀ u v : U, f u = f v := by
  have hne : (Finset.univ : Finset U).Nonempty := Finset.univ_nonempty_iff.mpr hconn.nonempty
  obtain ⟨u₀, _, hu₀_max⟩ := Finset.exists_max_image Finset.univ f hne
  have hstep : ∀ {u w : U}, f u = f u₀ → X.Adj u w → f w = f u₀ := by
    intro u w hfu hadj
    have heval := congr_fun hf u
    rw [adjMatrix_mulVec_apply_sum_filter, Pi.smul_apply, smul_eq_mul,
      ← card_filter_adj_eq_of_isRegularOfDegree hreg u, hfu] at heval
    have hconst_sum : ∑ x ∈ Finset.univ.filter (X.Adj u), f u₀ =
        ((Finset.univ.filter (X.Adj u)).card : ℝ) * f u₀ := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have hdiff_zero : ∑ x ∈ Finset.univ.filter (X.Adj u), (f u₀ - f x) = 0 := by
      rw [Finset.sum_sub_distrib, hconst_sum, heval, sub_self]
    have hzero_all := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      sub_nonneg.mpr (hu₀_max x (Finset.mem_univ x))).mp hdiff_zero
    have hw_zero := hzero_all w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hadj⟩)
    linarith
  have hwalk : ∀ {a b : U}, X.Walk a b → f a = f u₀ → f b = f u₀ := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons x y z hxy _ ih => exact fun hfx ↦ ih (hstep hfx hxy)
  exact fun u v ↦
    (hwalk (hconn.preconnected u₀ u).some rfl).trans
      (hwalk (hconn.preconnected u₀ v).some rfl).symm

private lemma adjMatrix_mulVec_comp_iso {Z : Type*} [Fintype Z]
    (Γ : SimpleGraph Z) [DecidableRel Γ.Adj] (α : Γ ≃g Γ) (f : Z → ℝ) :
    (Γ.adjMatrix ℝ) *ᵥ (f ∘ α) = ((Γ.adjMatrix ℝ) *ᵥ f) ∘ α := by
  ext z
  rw [Function.comp_apply, adjMatrix_mulVec_apply_sum_filter, adjMatrix_mulVec_apply_sum_filter]
  refine Finset.sum_bij (fun w _ ↦ α w) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ α.injective h)
    (fun w' hw' ↦ ⟨α.symm w', ?_, α.apply_symm_apply w'⟩) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact α.map_adj_iff.mpr hw
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw' ⊢
    exact α.map_adj_iff.mp (by simpa using hw')

private lemma dotProduct_adjMatrix_left {Z : Type*} [Fintype Z]
    (Γ : SimpleGraph Z) [DecidableRel Γ.Adj] (x y : Z → ℝ) :
    dotProduct ((Γ.adjMatrix ℝ) *ᵥ x) y =
      dotProduct x ((Γ.adjMatrix ℝ) *ᵥ y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm,
    ← Matrix.mulVec_transpose, transpose_adjMatrix]

private noncomputable def eigenCol {U : Type*} [Fintype U] [DecidableEq U]
    (X : SimpleGraph U) [DecidableRel X.Adj] (i u : U) : ℝ :=
  (X.isHermitian_adjMatrix_real.eigenvectorUnitary : Matrix U U ℝ) u i

private lemma eigenCol_orthonormal_and_complete {U : Type*} [Fintype U] [DecidableEq U]
    (X : SimpleGraph U) [DecidableRel X.Adj] :
    (∀ i : U, (X.adjMatrix ℝ) *ᵥ eigenCol X i =
      (X.isHermitian_adjMatrix_real.eigenvalues i) • eigenCol X i) ∧
    (∀ i : U, X.isHermitian_adjMatrix_real.eigenvalues i ∈ Set.range X.adjEigenvalues) ∧
    (∀ i j : U, (∑ u : U, eigenCol X i u * eigenCol X j u) = if i = j then 1 else 0) ∧
    (∀ (g : U → ℝ) (u : U),
      g u = ∑ i : U, (∑ u' : U, eigenCol X i u' * g u') * eigenCol X i u) := by
  set hA := X.isHermitian_adjMatrix_real
  set UX : Matrix U U ℝ := (hA.eigenvectorUnitary : Matrix U U ℝ)
  have hstar : star UX = UXᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hUtU : UXᵀ * UX = 1 := by
    rw [← hstar]
    exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hUUt : UX * UXᵀ = 1 := by
    rw [← hstar]
    exact Unitary.coe_mul_star_self hA.eigenvectorUnitary
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    have hcol : eigenCol X i = ⇑(hA.eigenvectorBasis i) :=
      funext fun u ↦ hA.eigenvectorUnitary_apply u i
    rw [hcol]
    exact hA.mulVec_eigenvectorBasis i
  · intro i
    have hm1 := hA.roots_charpoly_eq_eigenvalues
    have hm2 := X.roots_charpoly_adjMatrix_real
    have hmem : hA.eigenvalues i ∈ ((X.adjMatrix ℝ).charpoly).roots := by
      rw [hm1]
      exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, by simp⟩
    rw [hm2, Multiset.mem_map] at hmem
    obtain ⟨k, _, hk⟩ := hmem
    exact ⟨k, hk⟩
  · intro i j
    have hij := congr_fun (congr_fun hUtU i) j
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, eigenCol] using hij
  · intro g u
    have hmv : UX *ᵥ (UXᵀ *ᵥ g) = g := by
      rw [Matrix.mulVec_mulVec, hUUt, Matrix.one_mulVec]
    have hu := congr_fun hmv u
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hu
    rw [← hu]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp [eigenCol, UX]; ring

private lemma exists_const_eigenCol_of_connected_regular {U : Type*} [Fintype U] [DecidableEq U]
    {X : SimpleGraph U} [DecidableRel X.Adj] {d : ℕ}
    (hconn : X.Connected) (hreg : X.IsRegularOfDegree d) :
    ∃ (u₀ : U) (γ₀ : ℝ),
      γ₀ ≠ 0 ∧
      X.isHermitian_adjMatrix_real.eigenvalues u₀ = (d : ℝ) ∧
      (∀ u : U, eigenCol X u₀ u = γ₀) ∧
      (∀ i : U, i ≠ u₀ → (∑ u : U, eigenCol X i u) = 0) ∧
      (∀ i : U, i ≠ u₀ → X.isHermitian_adjMatrix_real.eigenvalues i ≠ (d : ℝ)) := by
  obtain ⟨hmul, _, horth, hexp⟩ := eigenCol_orthonormal_and_complete X
  set hA := X.isHermitian_adjMatrix_real
  obtain ⟨v₀⟩ := hconn.nonempty
  have _ : Nonempty U := ⟨v₀⟩
  let oneU : U → ℝ := fun _ ↦ 1
  have hex_i₀ : ∃ i₀ : U, (∑ u' : U, eigenCol X i₀ u') ≠ 0 := by
    by_contra hall
    push Not at hall
    have h1 := hexp oneU v₀
    have hz : ∀ i : U, (∑ u' : U, eigenCol X i u' * oneU u') * eigenCol X i v₀ = 0 := fun i ↦ by
      simp only [oneU, mul_one, hall i, zero_mul]
    simp only [oneU, hz, Finset.sum_const_zero] at h1
    norm_num at h1
  obtain ⟨u₀, hu₀_sum⟩ := hex_i₀
  have heig₀ : hA.eigenvalues u₀ = (d : ℝ) := by
    have hd1 : dotProduct ((X.adjMatrix ℝ) *ᵥ eigenCol X u₀) oneU =
        hA.eigenvalues u₀ * ∑ u' : U, eigenCol X u₀ u' := by
      rw [hmul u₀]
      simp [dotProduct, oneU, Finset.mul_sum]
    have hd2 : dotProduct ((X.adjMatrix ℝ) *ᵥ eigenCol X u₀) oneU =
        (d : ℝ) * ∑ u' : U, eigenCol X u₀ u' := by
      rw [dotProduct_adjMatrix_left, adjMatrix_mulVec_const_of_isRegularOfDegree hreg]
      simp [dotProduct, mul_comm, Finset.mul_sum]
    exact mul_right_cancel₀ hu₀_sum (hd1.symm.trans hd2)
  have hconst_u₀ : ∀ u v : U, eigenCol X u₀ u = eigenCol X u₀ v :=
    eq_const_of_connected_regular_eigenvector hconn hreg (heig₀ ▸ hmul u₀)
  set γ₀ : ℝ := eigenCol X u₀ v₀
  have hcol_u₀ : ∀ u : U, eigenCol X u₀ u = γ₀ := fun u ↦ hconst_u₀ u v₀
  have hγ₀_ne : γ₀ ≠ 0 := by
    intro h0
    have hnorm := horth u₀ u₀
    simp only [↓reduceIte, hcol_u₀, h0, mul_zero, Finset.sum_const_zero] at hnorm
    norm_num at hnorm
  have hsum_zero : ∀ i : U, i ≠ u₀ → (∑ u : U, eigenCol X i u) = 0 := by
    intro i hi
    have ho := horth i u₀
    simp only [hi, ↓reduceIte, hcol_u₀] at ho
    rw [← Finset.sum_mul] at ho
    exact (mul_eq_zero.mp ho).resolve_right hγ₀_ne
  have heig_ne : ∀ i : U, i ≠ u₀ → hA.eigenvalues i ≠ (d : ℝ) := by
    intro i hi heig_i
    have hci : ∀ u v : U, eigenCol X i u = eigenCol X i v :=
      eq_const_of_connected_regular_eigenvector hconn hreg (heig_i ▸ hmul i)
    have hsz := hsum_zero i hi
    have hci0 : ∀ u : U, eigenCol X i u = eigenCol X i v₀ := fun u ↦ hci u v₀
    simp only [hci0, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsz
    have hcard_pos : (Fintype.card U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hv0 : eigenCol X i v₀ = 0 := (mul_eq_zero.mp hsz).resolve_left hcard_pos
    have hnorm := horth i i
    simp only [↓reduceIte, hci0, hv0, mul_zero, Finset.sum_const_zero] at hnorm
    norm_num at hnorm
  exact ⟨u₀, γ₀, hγ₀_ne, heig₀, hcol_u₀, hsum_zero, heig_ne⟩

private lemma fst_apply_aut_eq_of_product_eigenbasis
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (Γ : SimpleGraph (V × W)) [DecidableRel Γ.Adj]
    {b₀ : W} {γ₀ : ℝ} (hγ₀ : γ₀ ≠ 0)
    (hcol_b₀ : ∀ w : W, eigenCol H b₀ w = γ₀)
    (μ : V → W → ℝ)
    (heig : ∀ (i : V) (b : W),
      (Γ.adjMatrix ℝ) *ᵥ (fun p : V × W ↦ eigenCol G i p.1 * eigenCol H b p.2) =
        (μ i b) • (fun p : V × W ↦ eigenCol G i p.1 * eigenCol H b p.2))
    (hsep : ∀ (i i' : V) (b' : W), b' ≠ b₀ → μ i' b' ≠ μ i b₀)
    (α : Γ ≃g Γ) (v : V) (w₁ w₂ : W) :
    (α (v, w₁)).1 = (α (v, w₂)).1 := by
  obtain ⟨_, _, _, hexpG⟩ := eigenCol_orthonormal_and_complete G
  obtain ⟨_, _, _, hexpH⟩ := eigenCol_orthonormal_and_complete H
  let ψ : V → W → (V × W → ℝ) := fun i b p ↦ eigenCol G i p.1 * eigenCol H b p.2
  have hexpProd : ∀ (F : V × W → ℝ) (u : V) (w : W),
      F (u, w) = ∑ i' : V, ∑ b' : W, dotProduct (ψ i' b') F * ψ i' b' (u, w) := by
    intro F u w
    have h1 := hexpG (fun u' ↦ F (u', w)) u
    rw [h1]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    have h2 : (∑ u' : V, eigenCol G i' u' * F (u', w)) =
        ∑ b' : W, dotProduct (ψ i' b') F * eigenCol H b' w := by
      have hH_u := fun u' : V ↦ hexpH (fun w' ↦ F (u', w')) w
      calc
        (∑ u' : V, eigenCol G i' u' * F (u', w))
            = ∑ u' : V, eigenCol G i' u' *
                (∑ b' : W, (∑ w' : W, eigenCol H b' w' * F (u', w')) * eigenCol H b' w) :=
            Finset.sum_congr rfl fun u' _ ↦ by rw [← hH_u u']
        _ = ∑ b' : W,
              (∑ u' : V, ∑ w' : W, eigenCol G i' u' * eigenCol H b' w' * F (u', w')) *
                eigenCol H b' w := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b' _ ↦ ?_
            simp_rw [← mul_assoc]
            rw [← Finset.sum_mul]
            refine congrArg (· * eigenCol H b' w) (Finset.sum_congr rfl fun u' _ ↦ ?_)
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun w' _ ↦ by ring
        _ = ∑ b' : W, dotProduct (ψ i' b') F * eigenCol H b' w := by
            refine Finset.sum_congr rfl fun b' _ ↦ congrArg (· * eigenCol H b' w) ?_
            simp [dotProduct, Fintype.sum_prod_type, ψ, mul_assoc]
    rw [h2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b' _ ↦ by dsimp only [ψ]; ring
  have hcolG_eq : ∀ i : V, eigenCol G i (α (v, w₁)).1 = eigenCol G i (α (v, w₂)).1 := by
    intro i
    let F : V × W → ℝ := ψ i b₀
    let Gα : V × W → ℝ := F ∘ α
    have hGα_eig : (Γ.adjMatrix ℝ) *ᵥ Gα = (μ i b₀) • Gα := by
      change (Γ.adjMatrix ℝ) *ᵥ (F ∘ α) = (μ i b₀) • (F ∘ α)
      rw [adjMatrix_mulVec_comp_iso Γ α F, heig i b₀]
      rfl
    have hcoeff_zero : ∀ (i' : V) (b' : W), b' ≠ b₀ → dotProduct (ψ i' b') Gα = 0 := by
      intro i' b' hb'
      have hd1 : dotProduct ((Γ.adjMatrix ℝ) *ᵥ ψ i' b') Gα =
          μ i' b' * dotProduct (ψ i' b') Gα := by
        rw [heig i' b', smul_dotProduct, smul_eq_mul]
      have hd2 : dotProduct ((Γ.adjMatrix ℝ) *ᵥ ψ i' b') Gα =
          μ i b₀ * dotProduct (ψ i' b') Gα := by
        rw [dotProduct_adjMatrix_left Γ, hGα_eig, dotProduct_smul, smul_eq_mul]
      have hsub : (μ i' b' - μ i b₀) * dotProduct (ψ i' b') Gα = 0 := by
        linarith [hd1.symm.trans hd2]
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (hsep i i' b' hb'))
    have hGα_val : ∀ w : W, Gα (v, w) =
        ∑ i' : V, dotProduct (ψ i' b₀) Gα * (eigenCol G i' v * γ₀) := by
      intro w
      rw [hexpProd Gα v w]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [Finset.sum_eq_single b₀]
      · dsimp only [ψ]
        rw [hcol_b₀ w]
      · intro b' _ hb'
        rw [hcoeff_zero i' b' hb', zero_mul]
      · intro hb₀
        exact False.elim (hb₀ (Finset.mem_univ b₀))
    have heq12 : Gα (v, w₁) = Gα (v, w₂) := (hGα_val w₁).trans (hGα_val w₂).symm
    have hF1 : Gα (v, w₁) = eigenCol G i (α (v, w₁)).1 * γ₀ := by
      dsimp only [Gα, F, ψ, Function.comp_apply]
      rw [hcol_b₀ (α (v, w₁)).2]
    have hF2 : Gα (v, w₂) = eigenCol G i (α (v, w₂)).1 * γ₀ := by
      dsimp only [Gα, F, ψ, Function.comp_apply]
      rw [hcol_b₀ (α (v, w₂)).2]
    exact mul_right_cancel₀ hγ₀ (hF1.symm.trans (heq12.trans hF2))
  let δ : V → ℝ := Pi.single (α (v, w₁)).1 1
  have hδ1 := hexpG δ (α (v, w₁)).1
  have hδ2 := hexpG δ (α (v, w₂)).1
  have hsum_eq : (∑ i : V, (∑ u' : V, eigenCol G i u' * δ u') * eigenCol G i (α (v, w₁)).1) =
      ∑ i : V, (∑ u' : V, eigenCol G i u' * δ u') * eigenCol G i (α (v, w₂)).1 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hcolG_eq i]
  have hval_eq : δ (α (v, w₁)).1 = δ (α (v, w₂)).1 := hδ1.trans (hsum_eq.trans hδ2.symm)
  simp only [δ, Pi.single_eq_same] at hval_eq
  by_contra hne
  rw [Pi.single_eq_of_ne (Ne.symm hne)] at hval_eq
  norm_num at hval_eq

private lemma mulVec_boxProd_prodVec {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    {f : V → ℝ} {g : W → ℝ} {lam μg : ℝ}
    (hf : (G.adjMatrix ℝ) *ᵥ f = lam • f) (hg : (H.adjMatrix ℝ) *ᵥ g = μg • g) :
    ((G □ H).adjMatrix ℝ) *ᵥ (fun p : V × W ↦ f p.1 * g p.2) =
      (lam + μg) • (fun p : V × W ↦ f p.1 * g p.2) := by
  ext ⟨u, w⟩
  rw [adjMatrix_mulVec_apply_ite, Fintype.sum_prod_type, Pi.smul_apply, smul_eq_mul]
  have hsplit : ∀ (u' : V) (w' : W),
      (if (G □ H).Adj (u, w) (u', w') then f u' * g w' else 0) =
        (if G.Adj u u' ∧ w = w' then f u' * g w' else 0) +
          (if H.Adj w w' ∧ u = u' then f u' * g w' else 0) := by
    intro u' w'
    simp only [boxProd_adj]
    by_cases h1 : G.Adj u u' ∧ w = w'
    · simp [h1]
    · by_cases h2 : H.Adj w w' ∧ u = u' <;> simp [h1, h2]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun u' w' ↦ if H.Adj w w' ∧ u = u' then f u' * g w' else 0)]
  have hs1 : (∑ x : V, ∑ y : W, if G.Adj u x ∧ w = y then f x * g y else 0) =
      (((G.adjMatrix ℝ) *ᵥ f) u) * g w := by
    rw [adjMatrix_mulVec_apply_ite, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single w]
    · by_cases hx : G.Adj u x <;> simp [hx]
    · intro y _ hy
      simp [hy.symm]
    · intro hw
      exact False.elim (hw (Finset.mem_univ w))
  have hs2 : (∑ y : W, ∑ x : V, if H.Adj w y ∧ u = x then f x * g y else 0) =
      f u * (((H.adjMatrix ℝ) *ᵥ g) w) := by
    rw [adjMatrix_mulVec_apply_ite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_eq_single u]
    · by_cases hy : H.Adj w y <;> simp [hy]
    · intro x _ hx
      simp [hx.symm]
    · intro hu
      exact False.elim (hu (Finset.mem_univ u))
  rw [hs1, hs2, congr_fun hf u, congr_fun hg w, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul]
  ring

private lemma mulVec_tensorProd_prodVec {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    {f : V → ℝ} {g : W → ℝ} {lam μg : ℝ}
    (hf : (G.adjMatrix ℝ) *ᵥ f = lam • f) (hg : (H.adjMatrix ℝ) *ᵥ g = μg • g) :
    ((G.tensorProd H).adjMatrix ℝ) *ᵥ (fun p : V × W ↦ f p.1 * g p.2) =
      (lam * μg) • (fun p : V × W ↦ f p.1 * g p.2) := by
  ext ⟨u, w⟩
  rw [adjMatrix_mulVec_apply_sum_filter, Pi.smul_apply, smul_eq_mul]
  have hprod : Finset.univ.filter ((G.tensorProd H).Adj (u, w)) =
      (Finset.univ.filter (G.Adj u)) ×ˢ (Finset.univ.filter (H.Adj w)) := by
    ext ⟨u', w'⟩
    simp [tensorProd_adj]
  rw [hprod, Finset.sum_product]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul,
    ← adjMatrix_mulVec_apply_sum_filter H g w, ← adjMatrix_mulVec_apply_sum_filter G f u,
    congr_fun hf u, congr_fun hg w, Pi.smul_apply, smul_eq_mul]
  ring

private lemma mulVec_lexProd_prodVec_apply {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : V → ℝ) (g : W → ℝ) (u : V) (w : W) :
    (((G.lexProd H).adjMatrix ℝ) *ᵥ (fun p : V × W ↦ f p.1 * g p.2)) (u, w) =
      (((G.adjMatrix ℝ) *ᵥ f) u) * (∑ w' : W, g w') +
        f u * (((H.adjMatrix ℝ) *ᵥ g) w) := by
  rw [adjMatrix_mulVec_apply_ite, Fintype.sum_prod_type]
  have hsplit : ∀ (u' : V) (w' : W),
      (if (G.lexProd H).Adj (u, w) (u', w') then f u' * g w' else 0) =
        (if G.Adj u u' then f u' * g w' else 0) +
          (if u = u' ∧ H.Adj w w' then f u' * g w' else 0) := by
    intro u' w'
    simp only [lexProd_adj]
    by_cases h1 : G.Adj u u'
    · have h2 : ¬ (u = u' ∧ H.Adj w w') := fun h ↦ G.loopless.irrefl u (h.1 ▸ h1)
      simp [h1, h2]
    · by_cases h2 : u = u' ∧ H.Adj w w' <;> simp [h1, h2]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hs1 : (∑ x : V, ∑ y : W, if G.Adj u x then f x * g y else 0) =
      (((G.adjMatrix ℝ) *ᵥ f) u) * (∑ w' : W, g w') := by
    rw [adjMatrix_mulVec_apply_ite, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : G.Adj u x
    · simp [hx, ← Finset.mul_sum]
    · simp [hx]
  have hs2 : (∑ x : V, ∑ y : W, if u = x ∧ H.Adj w y then f x * g y else 0) =
      f u * (((H.adjMatrix ℝ) *ᵥ g) w) := by
    rw [Finset.sum_eq_single u]
    · rw [adjMatrix_mulVec_apply_ite, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : H.Adj w y <;> simp [hy]
    · intro x _ hx
      simp [hx.symm]
    · intro hu
      exact False.elim (hu (Finset.mem_univ u))
  rw [hs1, hs2]

private lemma mulVec_lexProd_prodVec_const {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    {dH : ℕ} (hHr : H.IsRegularOfDegree dH)
    {f : V → ℝ} {γ₀ lam : ℝ} (hf : (G.adjMatrix ℝ) *ᵥ f = lam • f)
    {g : W → ℝ} (hg_const : ∀ w : W, g w = γ₀) :
    ((G.lexProd H).adjMatrix ℝ) *ᵥ (fun p : V × W ↦ f p.1 * g p.2) =
      ((Fintype.card W : ℝ) * lam + (dH : ℝ)) • (fun p : V × W ↦ f p.1 * g p.2) := by
  ext ⟨u, w⟩
  have hg_eig : (H.adjMatrix ℝ) *ᵥ g = (dH : ℝ) • g := by
    have hg_eq : g = γ₀ • (fun _ : W ↦ (1 : ℝ)) := funext fun z ↦ by simp [hg_const z]
    rw [hg_eq, Matrix.mulVec_smul, adjMatrix_mulVec_const_of_isRegularOfDegree hHr, smul_comm]
  rw [mulVec_lexProd_prodVec_apply, congr_fun hf u, congr_fun hg_eig w]
  simp only [Pi.smul_apply, smul_eq_mul, hg_const, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  ring

private lemma mulVec_lexProd_prodVec_zeroSum {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : V → ℝ) {g : W → ℝ} {μg : ℝ} (hg : (H.adjMatrix ℝ) *ᵥ g = μg • g)
    (hg_sum : (∑ w' : W, g w') = 0) :
    ((G.lexProd H).adjMatrix ℝ) *ᵥ (fun p : V × W ↦ f p.1 * g p.2) =
      μg • (fun p : V × W ↦ f p.1 * g p.2) := by
  ext ⟨u, w⟩
  rw [mulVec_lexProd_prodVec_apply, hg_sum, mul_zero, zero_add, congr_fun hg w]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- **Cartesian (Box) Product Spectral Rigidity Theorem**: if `G` and `H` are finite connected
regular simple graphs whose nonzero real adjacency eigenvalue differences are disjoint
(`λ₁ - λ₂ ≠ μ₁ - μ₂` whenever `λ₁ ≠ λ₂ ∈ Spec(G)` and `μ₁ ≠ μ₂ ∈ Spec(H)`), then
`boxProdAutHom G H` is a group isomorphism `(G ≃g G) × (H ≃g H) ≃* (G □ H ≃g G □ H)`. -/
noncomputable def boxProdAutMulEquivOfSpectralDisjoint
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {dG dH : ℕ} (hGc : G.Connected) (hGr : G.IsRegularOfDegree dG)
    (hHc : H.Connected) (hHr : H.IsRegularOfDegree dH)
    (hSpec : ∀ lam₁ ∈ Set.range G.adjEigenvalues, ∀ lam₂ ∈ Set.range G.adjEigenvalues,
      lam₁ ≠ lam₂ → ∀ μ₁ ∈ Set.range H.adjEigenvalues, ∀ μ₂ ∈ Set.range H.adjEigenvalues,
      μ₁ ≠ μ₂ → lam₁ - lam₂ ≠ μ₁ - μ₂) :
    (G ≃g G) × (H ≃g H) ≃* (G □ H ≃g G □ H) := by
  have _ : Nonempty V := hGc.nonempty
  have _ : Nonempty W := hHc.nonempty
  refine MulEquiv.ofBijective (boxProdAutHom G H) ⟨boxProdAutHom_injective G H, fun α ↦ ?_⟩
  obtain ⟨hmulG, hmemG, _, _⟩ := eigenCol_orthonormal_and_complete G
  obtain ⟨hmulH, hmemH, _, _⟩ := eigenCol_orthonormal_and_complete H
  obtain ⟨b₀, γ₀, hγ₀, heig_b₀, hcol_b₀, _, heigH_ne⟩ :=
    exists_const_eigenCol_of_connected_regular hHc hHr
  obtain ⟨i₀, δ₀, hδ₀, heig_i₀, hcol_i₀, _, heigG_ne⟩ :=
    exists_const_eigenCol_of_connected_regular hGc hGr
  set hAG := G.isHermitian_adjMatrix_real
  set hAH := H.isHermitian_adjMatrix_real
  have hfst : ∀ (β : G □ H ≃g G □ H) (v : V) (w₁ w₂ : W),
      (β (v, w₁)).1 = (β (v, w₂)).1 := by
    intro β v w₁ w₂
    refine fst_apply_aut_eq_of_product_eigenbasis G H (G □ H) hγ₀ hcol_b₀
      (fun i b ↦ hAG.eigenvalues i + hAH.eigenvalues b)
      (fun i b ↦ mulVec_boxProd_prodVec G H (hmulG i) (hmulH b)) ?_ β v w₁ w₂
    intro i i' b' hb' heq
    have hμ_ne : hAH.eigenvalues b' ≠ hAH.eigenvalues b₀ := by
      rw [heig_b₀]; exact heigH_ne b' hb'
    have heig_ne : hAG.eigenvalues i ≠ hAG.eigenvalues i' := fun h ↦
      hμ_ne (by linarith)
    exact hSpec _ (hmemG i) _ (hmemG i') heig_ne _ (hmemH b') _ (hmemH b₀) hμ_ne (by linarith)
  let swapBox : G □ H ≃g H □ G :=
    { toEquiv := Equiv.prodComm V W
      map_rel_iff' := fun {p q} ↦ by
        change (H.Adj p.2 q.2 ∧ p.1 = q.1) ∨ (G.Adj p.1 q.1 ∧ p.2 = q.2) ↔
          (G.Adj p.1 q.1 ∧ p.2 = q.2) ∨ (H.Adj p.2 q.2 ∧ p.1 = q.1)
        exact or_comm }
  have hsnd : ∀ (γ : G □ H ≃g G □ H) (u₁ u₂ : V) (w : W),
      (γ (u₁, w)).2 = (γ (u₂, w)).2 := by
    intro γ u₁ u₂ w
    let β : H □ G ≃g H □ G := swapBox.symm.trans (γ.trans swapBox)
    exact fst_apply_aut_eq_of_product_eigenbasis H G (H □ G) hδ₀ hcol_i₀
      (fun b i ↦ hAH.eigenvalues b + hAG.eigenvalues i)
      (fun b i ↦ mulVec_boxProd_prodVec H G (hmulH b) (hmulG i))
      (fun b b' i' hi' heq ↦ by
        have heig_ne : hAG.eigenvalues i' ≠ hAG.eigenvalues i₀ := by
          rw [heig_i₀]; exact heigG_ne i' hi'
        have hμ_ne : hAH.eigenvalues b ≠ hAH.eigenvalues b' := fun h ↦
          heig_ne (by linarith)
        exact hSpec _ (hmemG i') _ (hmemG i₀) heig_ne _ (hmemH b) _ (hmemH b') hμ_ne
          (by linarith))
      β w u₁ u₂
  obtain ⟨v₀⟩ := hGc.nonempty
  obtain ⟨w₀⟩ := hHc.nonempty
  let αG : G ≃g G :=
    { toFun := fun v ↦ (α (v, w₀)).1
      invFun := fun v ↦ (α.symm (v, w₀)).1
      left_inv := fun v ↦ by
        have h1 : (α.symm (α (v, w₀))).1 = v := by simp
        have h2 := hfst α.symm (α (v, w₀)).1 (α (v, w₀)).2 w₀
        exact h2.symm.trans h1
      right_inv := fun v ↦ by
        have h1 : (α (α.symm (v, w₀))).1 = v := by simp
        have h2 := hfst α (α.symm (v, w₀)).1 (α.symm (v, w₀)).2 w₀
        exact h2.symm.trans h1
      map_rel_iff' := fun {u₁ u₂} ↦ by
        have hp₁ : α (u₁, w₀) = ((α (u₁, w₀)).1, (α (v₀, w₀)).2) :=
          Prod.ext rfl (hsnd α u₁ v₀ w₀)
        have hp₂ : α (u₂, w₀) = ((α (u₂, w₀)).1, (α (v₀, w₀)).2) :=
          Prod.ext rfl (hsnd α u₂ v₀ w₀)
        have hadj := @RelIso.map_rel_iff' _ _ _ _ α (u₁, w₀) (u₂, w₀)
        change (G □ H).Adj (α (u₁, w₀)) (α (u₂, w₀)) ↔ (G □ H).Adj (u₁, w₀) (u₂, w₀) at hadj
        rw [hp₁, hp₂, boxProd_adj, boxProd_adj] at hadj
        simpa [H.loopless.irrefl] using hadj }
  let αH : H ≃g H :=
    { toFun := fun w ↦ (α (v₀, w)).2
      invFun := fun w ↦ (α.symm (v₀, w)).2
      left_inv := fun w ↦ by
        have h1 : (α.symm (α (v₀, w))).2 = w := by simp
        have h2 := hsnd α.symm (α (v₀, w)).1 v₀ (α (v₀, w)).2
        exact h2.symm.trans h1
      right_inv := fun w ↦ by
        have h1 : (α (α.symm (v₀, w))).2 = w := by simp
        have h2 := hsnd α (α.symm (v₀, w)).1 v₀ (α.symm (v₀, w)).2
        exact h2.symm.trans h1
      map_rel_iff' := fun {w₁ w₂} ↦ by
        have hp₁ : α (v₀, w₁) = ((α (v₀, w₀)).1, (α (v₀, w₁)).2) :=
          Prod.ext (hfst α v₀ w₁ w₀) rfl
        have hp₂ : α (v₀, w₂) = ((α (v₀, w₀)).1, (α (v₀, w₂)).2) :=
          Prod.ext (hfst α v₀ w₂ w₀) rfl
        have hadj := @RelIso.map_rel_iff' _ _ _ _ α (v₀, w₁) (v₀, w₂)
        change (G □ H).Adj (α (v₀, w₁)) (α (v₀, w₂)) ↔ (G □ H).Adj (v₀, w₁) (v₀, w₂) at hadj
        rw [hp₁, hp₂, boxProd_adj, boxProd_adj] at hadj
        simpa [G.loopless.irrefl] using hadj }
  exact ⟨(αG, αH), RelIso.ext fun ⟨v, w⟩ ↦ Prod.ext (hfst α v w₀ w) (hsnd α v₀ v w)⟩

/-- **Direct (Tensor) Product Spectral Rigidity Theorem**: if `G` and `H` are finite connected
regular simple graphs with `0 ∉ Spec(G)`, `0 ∉ Spec(H)`, and disjoint non-unit eigenvalue ratios
(`λ₁ / λ₂ ≠ μ₁ / μ₂` whenever `λ₁ ≠ λ₂ ∈ Spec(G)` and `μ₁ ≠ μ₂ ∈ Spec(H)`), then
`tensorProdAutHom G H` is a group isomorphism
`(G ≃g G) × (H ≃g H) ≃* (G.tensorProd H ≃g G.tensorProd H)`. -/
noncomputable def tensorProdAutMulEquivOfSpectralDisjoint
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {dG dH : ℕ} (hGc : G.Connected) (hGr : G.IsRegularOfDegree dG)
    (hHc : H.Connected) (hHr : H.IsRegularOfDegree dH)
    (hG0 : (0 : ℝ) ∉ Set.range G.adjEigenvalues)
    (hH0 : (0 : ℝ) ∉ Set.range H.adjEigenvalues)
    (hSpec : ∀ lam₁ ∈ Set.range G.adjEigenvalues, ∀ lam₂ ∈ Set.range G.adjEigenvalues,
      lam₁ ≠ lam₂ → ∀ μ₁ ∈ Set.range H.adjEigenvalues, ∀ μ₂ ∈ Set.range H.adjEigenvalues,
      μ₁ ≠ μ₂ → lam₁ / lam₂ ≠ μ₁ / μ₂) :
    (G ≃g G) × (H ≃g H) ≃* (G.tensorProd H ≃g G.tensorProd H) := by
  have _ : Nonempty V := hGc.nonempty
  have _ : Nonempty W := hHc.nonempty
  refine MulEquiv.ofBijective (tensorProdAutHom G H)
    ⟨tensorProdAutHom_injective G H, fun α ↦ ?_⟩
  obtain ⟨hmulG, hmemG, _, _⟩ := eigenCol_orthonormal_and_complete G
  obtain ⟨hmulH, hmemH, _, _⟩ := eigenCol_orthonormal_and_complete H
  obtain ⟨b₀, γ₀, hγ₀, heig_b₀, hcol_b₀, _, heigH_ne⟩ :=
    exists_const_eigenCol_of_connected_regular hHc hHr
  obtain ⟨i₀, δ₀, hδ₀, heig_i₀, hcol_i₀, _, heigG_ne⟩ :=
    exists_const_eigenCol_of_connected_regular hGc hGr
  set hAG := G.isHermitian_adjMatrix_real
  set hAH := H.isHermitian_adjMatrix_real
  have heigG_nz : ∀ i : V, hAG.eigenvalues i ≠ 0 := fun i h0 ↦ hG0 (h0 ▸ hmemG i)
  have heigH_nz : ∀ b : W, hAH.eigenvalues b ≠ 0 := fun b h0 ↦ hH0 (h0 ▸ hmemH b)
  have hfst : ∀ (β : G.tensorProd H ≃g G.tensorProd H) (v : V) (w₁ w₂ : W),
      (β (v, w₁)).1 = (β (v, w₂)).1 := by
    intro β v w₁ w₂
    refine fst_apply_aut_eq_of_product_eigenbasis G H (G.tensorProd H) hγ₀ hcol_b₀
      (fun i b ↦ hAG.eigenvalues i * hAH.eigenvalues b)
      (fun i b ↦ mulVec_tensorProd_prodVec G H (hmulG i) (hmulH b)) ?_ β v w₁ w₂
    intro i i' b' hb' heq
    have hμ_ne : hAH.eigenvalues b' ≠ hAH.eigenvalues b₀ := by
      rw [heig_b₀]; exact heigH_ne b' hb'
    have heig_ne : hAG.eigenvalues i ≠ hAG.eigenvalues i' := by
      intro hEq
      rw [hEq] at heq
      exact hμ_ne (mul_left_cancel₀ (heigG_nz i') heq)
    have hrat : hAG.eigenvalues i / hAG.eigenvalues i' =
        hAH.eigenvalues b' / hAH.eigenvalues b₀ := by
      rw [div_eq_div_iff (heigG_nz i') (heigH_nz b₀)]
      linarith
    exact hSpec _ (hmemG i) _ (hmemG i') heig_ne _ (hmemH b') _ (hmemH b₀) hμ_ne hrat
  let swapTen : G.tensorProd H ≃g H.tensorProd G :=
    { toEquiv := Equiv.prodComm V W
      map_rel_iff' := fun {p q} ↦ by
        change H.Adj p.2 q.2 ∧ G.Adj p.1 q.1 ↔ G.Adj p.1 q.1 ∧ H.Adj p.2 q.2
        exact and_comm }
  have hsnd : ∀ (γ : G.tensorProd H ≃g G.tensorProd H) (u₁ u₂ : V) (w : W),
      (γ (u₁, w)).2 = (γ (u₂, w)).2 := by
    intro γ u₁ u₂ w
    let β : H.tensorProd G ≃g H.tensorProd G := swapTen.symm.trans (γ.trans swapTen)
    exact fst_apply_aut_eq_of_product_eigenbasis H G (H.tensorProd G) hδ₀ hcol_i₀
      (fun b i ↦ hAH.eigenvalues b * hAG.eigenvalues i)
      (fun b i ↦ mulVec_tensorProd_prodVec H G (hmulH b) (hmulG i))
      (fun b b' i' hi' heq ↦ by
        have heig_ne : hAG.eigenvalues i' ≠ hAG.eigenvalues i₀ := by
          rw [heig_i₀]; exact heigG_ne i' hi'
        have hμ_ne : hAH.eigenvalues b ≠ hAH.eigenvalues b' := by
          intro hEq
          rw [hEq] at heq
          exact heig_ne (mul_left_cancel₀ (heigH_nz b') heq)
        have hrat : hAG.eigenvalues i' / hAG.eigenvalues i₀ =
            hAH.eigenvalues b / hAH.eigenvalues b' := by
          rw [div_eq_div_iff (heigG_nz i₀) (heigH_nz b')]
          linarith
        exact hSpec _ (hmemG i') _ (hmemG i₀) heig_ne _ (hmemH b) _ (hmemH b') hμ_ne hrat)
      β w u₁ u₂
  have hdG_pos : 0 < dG := by
    by_contra h0
    have hd0 : (dG : ℝ) = 0 := by exact_mod_cast (by omega : dG = 0)
    exact heigG_nz i₀ (heig_i₀.trans hd0)
  have hdH_pos : 0 < dH := by
    by_contra h0
    have hd0 : (dH : ℝ) = 0 := by exact_mod_cast (by omega : dH = 0)
    exact heigH_nz b₀ (heig_b₀.trans hd0)
  obtain ⟨v₀⟩ := hGc.nonempty
  obtain ⟨w₀⟩ := hHc.nonempty
  obtain ⟨v₁, hv₁_mem⟩ := Finset.card_pos.mp
    (by rw [card_filter_adj_eq_of_isRegularOfDegree hGr v₀]; exact hdG_pos)
  have hv₀₁ : G.Adj v₀ v₁ := (Finset.mem_filter.mp hv₁_mem).2
  obtain ⟨w₁, hw₁_mem⟩ := Finset.card_pos.mp
    (by rw [card_filter_adj_eq_of_isRegularOfDegree hHr w₀]; exact hdH_pos)
  have hw₀₁ : H.Adj w₀ w₁ := (Finset.mem_filter.mp hw₁_mem).2
  let αG_eq : Equiv.Perm V :=
    { toFun := fun v ↦ (α (v, w₀)).1
      invFun := fun v ↦ (α.symm (v, w₀)).1
      left_inv := fun v ↦ (hfst α.symm (α (v, w₀)).1 (α (v, w₀)).2 w₀).symm.trans (by simp)
      right_inv := fun v ↦ (hfst α (α.symm (v, w₀)).1 (α.symm (v, w₀)).2 w₀).symm.trans (by simp) }
  let αH_eq : Equiv.Perm W :=
    { toFun := fun w ↦ (α (v₀, w)).2
      invFun := fun w ↦ (α.symm (v₀, w)).2
      left_inv := fun w ↦ (hsnd α.symm (α (v₀, w)).1 v₀ (α (v₀, w)).2).symm.trans (by simp)
      right_inv := fun w ↦ (hsnd α (α.symm (v₀, w)).1 v₀ (α.symm (v₀, w)).2).symm.trans (by simp) }
  have hα_prod : ∀ (v : V) (w : W), α (v, w) = (αG_eq v, αH_eq w) := fun v w ↦
    Prod.ext (hfst α v w w₀) (hsnd α v v₀ w)
  have hbase_adj : (G.tensorProd H).Adj (α (v₀, w₀)) (α (v₁, w₁)) :=
    α.map_adj_iff.mpr ⟨hv₀₁, hw₀₁⟩
  rw [hα_prod v₀ w₀, hα_prod v₁ w₁, tensorProd_adj] at hbase_adj
  let αG : G ≃g G :=
    { toEquiv := αG_eq
      map_rel_iff' := fun {u₁ u₂} ↦ by
        refine ⟨fun hadj_img ↦ ?_, fun hadj ↦ ?_⟩
        · have hpair : (G.tensorProd H).Adj (αG_eq u₁, αH_eq w₀) (αG_eq u₂, αH_eq w₁) :=
            ⟨hadj_img, hbase_adj.2⟩
          rw [← hα_prod u₁ w₀, ← hα_prod u₂ w₁] at hpair
          exact (α.map_adj_iff.mp hpair).1
        · have hpair : (G.tensorProd H).Adj (u₁, w₀) (u₂, w₁) := ⟨hadj, hw₀₁⟩
          have himg := α.map_adj_iff.mpr hpair
          rw [hα_prod u₁ w₀, hα_prod u₂ w₁] at himg
          exact himg.1 }
  let αH : H ≃g H :=
    { toEquiv := αH_eq
      map_rel_iff' := fun {z₁ z₂} ↦ by
        refine ⟨fun hadj_img ↦ ?_, fun hadj ↦ ?_⟩
        · have hpair : (G.tensorProd H).Adj (αG_eq v₀, αH_eq z₁) (αG_eq v₁, αH_eq z₂) :=
            ⟨hbase_adj.1, hadj_img⟩
          rw [← hα_prod v₀ z₁, ← hα_prod v₁ z₂] at hpair
          exact (α.map_adj_iff.mp hpair).2
        · have hpair : (G.tensorProd H).Adj (v₀, z₁) (v₁, z₂) := ⟨hv₀₁, hadj⟩
          have himg := α.map_adj_iff.mpr hpair
          rw [hα_prod v₀ z₁, hα_prod v₁ z₂] at himg
          exact himg.2 }
  exact ⟨(αG, αH), RelIso.ext fun ⟨v, w⟩ ↦ (hα_prod v w).symm⟩

/-- **Lexicographic Product Spectral Rigidity Theorem**: let `G : SimpleGraph V` be any finite
simple graph and let `H : SimpleGraph W` be a finite connected `dH`-regular simple graph. If
`dH - μ ≠ -(Fintype.card W : ℝ) * λ` for every `μ ∈ Spec(H) \ {dH}` and every `λ ∈ Spec(G)`, then
`lexProdWreathHom G H` is a group isomorphism `LexWreathAut G H ≃* (G.lexProd H ≃g G.lexProd H)`. -/
noncomputable def lexProdAutMulEquivOfSpectralDisjoint
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {dH : ℕ} (hHc : H.Connected) (hHr : H.IsRegularOfDegree dH)
    (hSpec : ∀ lam ∈ Set.range G.adjEigenvalues, ∀ μ ∈ Set.range H.adjEigenvalues,
      μ ≠ (dH : ℝ) → (dH : ℝ) - μ ≠ -(Fintype.card W : ℝ) * lam) :
    LexWreathAut G H ≃* (G.lexProd H ≃g G.lexProd H) := by
  have _ : Nonempty W := hHc.nonempty
  refine MulEquiv.ofBijective (lexProdWreathHom G H) ⟨lexProdWreathHom_injective G H, fun α ↦ ?_⟩
  obtain ⟨hmulG, hmemG, _, _⟩ := eigenCol_orthonormal_and_complete G
  obtain ⟨hmulH, hmemH, _, _⟩ := eigenCol_orthonormal_and_complete H
  obtain ⟨b₀, γ₀, hγ₀, _, hcol_b₀, hsum_zero, heigH_ne⟩ :=
    exists_const_eigenCol_of_connected_regular hHc hHr
  set hAG := G.isHermitian_adjMatrix_real
  set hAH := H.isHermitian_adjMatrix_real
  let μLex : V → W → ℝ := fun i b ↦
    if b = b₀ then (Fintype.card W : ℝ) * hAG.eigenvalues i + (dH : ℝ) else hAH.eigenvalues b
  have heigLex : ∀ (i : V) (b : W),
      ((G.lexProd H).adjMatrix ℝ) *ᵥ (fun p : V × W ↦ eigenCol G i p.1 * eigenCol H b p.2) =
        (μLex i b) • (fun p : V × W ↦ eigenCol G i p.1 * eigenCol H b p.2) := by
    intro i b
    by_cases hb : b = b₀
    · subst hb
      simpa [μLex] using mulVec_lexProd_prodVec_const G H hHr (hmulG i) hcol_b₀
    · simpa [μLex, hb] using mulVec_lexProd_prodVec_zeroSum G H _ (hmulH b) (hsum_zero b hb)
  have hfst : ∀ (β : G.lexProd H ≃g G.lexProd H) (u : V) (w₁ w₂ : W),
      (β (u, w₁)).1 = (β (u, w₂)).1 := by
    intro β u w₁ w₂
    refine fst_apply_aut_eq_of_product_eigenbasis G H (G.lexProd H) hγ₀ hcol_b₀ μLex heigLex
      ?_ β u w₁ w₂
    intro i _ b' hb' heq
    simp only [μLex, hb', ↓reduceIte] at heq
    exact hSpec _ (hmemG i) _ (hmemH b') (heigH_ne b' hb') (by linarith)
  obtain ⟨w₀⟩ := hHc.nonempty
  let σEq : Equiv.Perm V :=
    { toFun := fun u ↦ (α (u, w₀)).1
      invFun := fun u ↦ (α.symm (u, w₀)).1
      left_inv := fun u ↦ (hfst α.symm (α (u, w₀)).1 (α (u, w₀)).2 w₀).symm.trans (by simp)
      right_inv := fun u ↦ (hfst α (α.symm (u, w₀)).1 (α.symm (u, w₀)).2 w₀).symm.trans (by simp) }
  let σG : G ≃g G :=
    { toEquiv := σEq
      map_rel_iff' := fun {u₁ u₂} ↦ by
        by_cases hu : u₁ = u₂
        · subst hu
          simp
        · have hσ_ne : σEq u₁ ≠ σEq u₂ := σEq.injective.ne hu
          have hadj := @RelIso.map_rel_iff' _ _ _ _ α (u₁, w₀) (u₂, w₀)
          change (G.lexProd H).Adj (α (u₁, w₀)) (α (u₂, w₀)) ↔
            (G.lexProd H).Adj (u₁, w₀) (u₂, w₀) at hadj
          have hres : G.Adj (α (u₁, w₀)).1 (α (u₂, w₀)).1 ↔ G.Adj u₁ u₂ := by
            simpa [lexProd_adj, hu, show (α (u₁, w₀)).1 ≠ (α (u₂, w₀)).1 from hσ_ne] using hadj
          exact hres }
  let fH : V → (H ≃g H) := fun v ↦
    { toFun := fun w ↦ (α (σG.symm v, w)).2
      invFun := fun w ↦ (α.symm (v, w)).2
      left_inv := fun w ↦ by
        have hp : α (σG.symm v, w) = (v, (α (σG.symm v, w)).2) :=
          Prod.ext ((hfst α (σG.symm v) w w₀).trans (σG.apply_symm_apply v)) rfl
        have h := congrArg Prod.snd (α.symm_apply_apply (σG.symm v, w))
        rwa [hp] at h
      right_inv := fun w ↦ by
        have hp : α.symm (v, w) = (σG.symm v, (α.symm (v, w)).2) :=
          Prod.ext (hfst α.symm v w w₀) rfl
        have h := congrArg Prod.snd (α.apply_symm_apply (v, w))
        rwa [hp] at h
      map_rel_iff' := fun {w₁ w₂} ↦ by
        have hp₁ : α (σG.symm v, w₁) = (v, (α (σG.symm v, w₁)).2) :=
          Prod.ext ((hfst α (σG.symm v) w₁ w₀).trans (σG.apply_symm_apply v)) rfl
        have hp₂ : α (σG.symm v, w₂) = (v, (α (σG.symm v, w₂)).2) :=
          Prod.ext ((hfst α (σG.symm v) w₂ w₀).trans (σG.apply_symm_apply v)) rfl
        have hadj := @RelIso.map_rel_iff' _ _ _ _ α (σG.symm v, w₁) (σG.symm v, w₂)
        change (G.lexProd H).Adj (α (σG.symm v, w₁)) (α (σG.symm v, w₂)) ↔
          (G.lexProd H).Adj (σG.symm v, w₁) (σG.symm v, w₂) at hadj
        rw [hp₁, hp₂, lexProd_adj, lexProd_adj] at hadj
        simpa [G.loopless.irrefl] using hadj }
  refine ⟨⟨fH, σG⟩, RelIso.ext fun ⟨u, w⟩ ↦ Prod.ext (hfst α u w₀ w) ?_⟩
  change (α (σG.symm (σG u), w)).2 = (α (u, w)).2
  rw [σG.symm_apply_apply]

end SpectralRigidity

end SimpleGraph
