module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# Tree Code Spaces and Iterated Maximum-Metric Products

When iterated function systems are generalized from unary self-maps $X \to X$ to $m$-ary maps
$X^m \to X$ (Mihail–Miculescu, Strobin–Swaczyna), classical symbolic sequences
$\mathbb{N} \to \iota$ are replaced by $m$-ary labeled trees whose depth-$r$ layer assigns an
alphabet symbol in $\iota$ to each path in $\{0, \dots, m - 1\}^r$. This module develops the
$m$-ary tree code space hierarchy, exact finite cardinalities, branch shifts, subtree restrictions,
prefix truncations and grafting, big-endian base-$m$ radix path indexing, nested supremum-metric
product spaces, and classical unary ($m = 1$) specializations.

## Main declarations
- `Dynamics.CodeLayer`, `Dynamics.CodePrefix`, `Dynamics.CodeWord`, `Dynamics.CodeSpace`: the
  depth-$r$ tree layer space $\Omega_{r+1}(\iota, m)$, depth-$k$ prefix space
  ${}_k\Omega(\iota, m)$, finite tree word space $\Omega_<(\iota, m)$, and infinite tree code
  space $\Omega(\iota, m)$.
- `Dynamics.card_codeLayer`, `Dynamics.card_codePrefix`, `Dynamics.card_codePrefix_eq_pow_sum`:
  exact finite cardinalities $|\Omega_{r+1}(\iota, m)| = |\iota|^{m^r}$ and
  $|{}_k\Omega(\iota, m)| = \prod_{r < k} |\iota|^{m^r} = |\iota|^{\sum_{r < k} m^r}$.
- `Dynamics.CodePrefix.snocEquiv`, `Dynamics.CodePrefix.consEquiv`, `Dynamics.CodePrefix.graft`,
  `Dynamics.CodePrefix.extendConst`, `Dynamics.CodeSpace.prefixOf`: bottom-up and top-down prefix
  decompositions, $p + q$ subtree grafting, constant layer extension, and infinite prefix
  truncation.
- `Dynamics.pathRadixEquiv`, `Dynamics.IteratedProduct`,
  `Dynamics.IteratedProduct.isometryEquivFun`, `Dynamics.IteratedProduct.pathIsometryEquivFlat`,
  `Dynamics.IteratedProduct.isometryEquivFlat`: big-endian base-$m$ path equivalence
  $(\mathrm{Fin}\,k \to \mathrm{Fin}\,m) \simeq \mathrm{Fin}(m^k)$ and the recursive $m$-ary
  supremum-metric product space $X_k$ with its path and flattened isometric equivalences.
- `Dynamics.CodeLayer.equivUnary`, `Dynamics.CodePrefix.equivUnary`,
  `Dynamics.CodeSpace.equivUnary`, `Dynamics.unaryPathIsometryEquiv`: canonical bijections and
  isometric equivalence in the classical unary case $m = 1$.

## Source correspondence
- `sec:generalized-code-space`: module overview.
- `def:code-layer-and-space`: `Dynamics.CodeLayer`, `Dynamics.CodeLayer.equivFun`,
  `Dynamics.CodeLayer.zeroEquiv`, `Dynamics.CodeLayer.succEquiv`, `Dynamics.CodePrefix`,
  `Dynamics.CodePrefix.equivPi`, `Dynamics.CodePrefix.empty`, `Dynamics.CodePrefix.instUniqueZero`,
  `Dynamics.CodePrefix.oneEquiv`, `Dynamics.CodePrefix.snoc`, `Dynamics.CodePrefix.init`,
  `Dynamics.CodePrefix.snocEquiv`, `Dynamics.CodeWord`, `Dynamics.CodeWord.equivSigma`,
  `Dynamics.CodeSpace`, `Dynamics.CodeSpace.equivPi`, `Dynamics.CodeSpace.prefixOf`,
  `Dynamics.CodePrefix.extendConst`, `Dynamics.CodeSpace.prefixOf_extendConst`,
  `Dynamics.CodeSpace.rightInverse_extendConst`, `Dynamics.CodeSpace.prefixOf_surjective`.
- `lem:code-cardinalities`: `Dynamics.card_codeLayer`, `Dynamics.card_codePrefix`,
  `Dynamics.card_codePrefix_eq_pow_sum`.
- `def:code-shift-and-subtree`: `Dynamics.CodeLayer.child`, `Dynamics.CodeLayer.subtree`,
  `Dynamics.CodeLayer.reindex`, `Dynamics.CodePrefix.rootSymbol`, `Dynamics.CodePrefix.child`,
  `Dynamics.CodePrefix.cons`, `Dynamics.CodePrefix.consEquiv`, `Dynamics.CodePrefix.truncate`,
  `Dynamics.CodePrefix.subtree`, `Dynamics.CodePrefix.graft`, `Dynamics.CodePrefix.truncate_graft`,
  `Dynamics.CodePrefix.subtree_graft`, `Dynamics.CodePrefix.graft_truncate_subtree`,
  `Dynamics.CodePrefix.reindex`, `Dynamics.CodeSpace.rootSymbol`, `Dynamics.CodeSpace.child`,
  `Dynamics.CodeSpace.subtree`, `Dynamics.CodeSpace.rootSymbol_prefixOf`,
  `Dynamics.CodeSpace.prefixOf_child`, `Dynamics.CodeSpace.prefixOf_subtree`.
- `def:iterated-product-and-radix`: `Dynamics.pathRadixEquiv`, `Dynamics.pathRadixEquiv_apply_val`,
  `Dynamics.pathRadixEquiv_symm_apply_val`, `Dynamics.pathRadixEquiv_snoc_val`,
  `Dynamics.IteratedProduct`, `Dynamics.IteratedProduct.equivFun`,
  `Dynamics.IteratedProduct.instPseudoMetricSpace`, `Dynamics.IteratedProduct.instMetricSpace`,
  `Dynamics.IteratedProduct.isometryEquivFun`, `Dynamics.IteratedProduct.pathIsometryEquivFlat`,
  `Dynamics.IteratedProduct.isometryEquivFlat`.
- `prop:unary-code-specialization`: `Dynamics.CodeLayer.equivUnary`,
  `Dynamics.CodePrefix.equivUnary`, `Dynamics.CodeSpace.equivUnary`,
  `Dynamics.unaryPathIsometryEquiv`.
-/

@[expose] public section

namespace Dynamics

section CodeLayers

variable {ι : Type*} {m r p : ℕ}

/-- Depth-$r$ tree code layer $\Omega_{r+1}(\iota, m)$ over alphabet $\iota$ and branching arity
$m$, assigning a symbol in $\iota$ to each path $\epsilon : \mathrm{Fin}\,r \to \mathrm{Fin}\,m$. -/
structure CodeLayer (ι : Type*) (m r : ℕ) where
  /-- Underlying map assigning an alphabet symbol in $\iota$ to each path of length $r$. -/
  ofPath : (Fin r → Fin m) → ι

namespace CodeLayer

/-- Function-like coercion of `CodeLayer ι m r` to `(Fin r → Fin m) → ι` (inducing `CoeFun`). -/
instance instFunLike : FunLike (CodeLayer ι m r) (Fin r → Fin m) ι where
  coe := ofPath
  coe_injective
    | ⟨_⟩, ⟨_⟩, rfl => rfl

@[ext] lemma ext {w₁ w₂ : CodeLayer ι m r} (h : ∀ ε : Fin r → Fin m, w₁ ε = w₂ ε) : w₁ = w₂ :=
  DFunLike.ext w₁ w₂ h

@[simp, grind =] lemma coe_mk (f : (Fin r → Fin m) → ι) : ⇑(mk f) = f := rfl

@[simp, grind =] lemma mk_apply (f : (Fin r → Fin m) → ι) (ε : Fin r → Fin m) :
    (mk f) ε = f ε := rfl

@[simp, grind =] lemma ofPath_eq_coe (w : CodeLayer ι m r) : w.ofPath = ⇑w := rfl

/-- Canonical equivalence between `CodeLayer ι m r` and `(Fin r → Fin m) → ι`. -/
@[simps] def equivFun (ι : Type*) (m r : ℕ) : CodeLayer ι m r ≃ ((Fin r → Fin m) → ι) where
  toFun w := ⇑w
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Constant code layer assigning `a : ι` to every path of length `r`. -/
def const (m r : ℕ) (a : ι) : CodeLayer ι m r := ⟨fun _ ↦ a⟩

lemma const_def (m r : ℕ) (a : ι) : const m r a = ⟨fun _ ↦ a⟩ := rfl

@[simp, grind =] lemma const_apply (m r : ℕ) (a : ι) (ε : Fin r → Fin m) : const m r a ε = a := rfl

/-- Inhabited instance on `CodeLayer` induced by `[Inhabited ι]`. -/
instance instInhabited [Inhabited ι] : Inhabited (CodeLayer ι m r) := ⟨const m r default⟩

/-- Nonempty instance on `CodeLayer` induced by `[Nonempty ι]`. -/
instance instNonempty [Nonempty ι] : Nonempty (CodeLayer ι m r) :=
  Nonempty.map (const m r) ‹Nonempty ι›

/-- Decidable equality on `CodeLayer` induced by `[DecidableEq ι]`. -/
@[instance_reducible] def instDecidableEq [DecidableEq ι] : DecidableEq (CodeLayer ι m r) :=
  (equivFun ι m r).decidableEq
attribute [instance] instDecidableEq

/-- Finiteness of `CodeLayer` over a finite alphabet `[Finite ι]`. -/
instance instFinite [Finite ι] : Finite (CodeLayer ι m r) :=
  Finite.of_equiv ((Fin r → Fin m) → ι) (equivFun ι m r).symm

/-- `Fintype` structure on `CodeLayer` induced by `[Fintype ι]`. -/
instance instFintype [Fintype ι] : Fintype (CodeLayer ι m r) :=
  Fintype.ofEquiv ((Fin r → Fin m) → ι) (equivFun ι m r).symm

/-- Canonical equivalence between the depth-$0$ layer $\Omega_1(\iota, m)$ and $\iota$. -/
@[simps] def zeroEquiv (ι : Type*) (m : ℕ) : CodeLayer ι m 0 ≃ ι where
  toFun w := w Fin.elim0
  invFun a := const m 0 a
  left_inv w := ext fun _ ↦ congr_arg w (Subsingleton.elim _ _)
  right_inv _ := rfl

/-- The $i$-th child layer $\gamma^{(i)} \in \Omega_{r+1}(\iota, m)$ of a depth-$(r + 1)$ layer
$\gamma \in \Omega_{r+2}(\iota, m)$, obtained by fixing the first branch $i \in \mathrm{Fin}\,m$. -/
def child (w : CodeLayer ι m (r + 1)) (i : Fin m) : CodeLayer ι m r := ⟨fun ε ↦ w (Fin.cons i ε)⟩

lemma child_def (w : CodeLayer ι m (r + 1)) (i : Fin m) :
    w.child i = ⟨fun ε ↦ w (Fin.cons i ε)⟩ := rfl

@[simp, grind =] lemma child_apply (w : CodeLayer ι m (r + 1)) (i : Fin m) (ε : Fin r → Fin m) :
    w.child i ε = w (Fin.cons i ε) := rfl

@[simp, grind =] lemma child_const (m r : ℕ) (a : ι) (i : Fin m) :
    (const m (r + 1) a).child i = const m r a := rfl

/-- Recursive equivalence $(\mathrm{Fin}\,m \to \Omega_{r+1}(\iota, m)) \simeq
\Omega_{r+2}(\iota, m)$ realizing $\Omega_{r+2} \simeq (\Omega_{r+1})^m$. -/
@[simps symm_apply]
def succEquiv (ι : Type*) (m r : ℕ) : (Fin m → CodeLayer ι m r) ≃ CodeLayer ι m (r + 1) where
  toFun g := ⟨fun ε ↦ g (ε 0) (Fin.tail ε)⟩
  invFun w := w.child
  left_inv g := funext fun i ↦ ext fun ε ↦ by simp
  right_inv w := ext fun ε ↦ by simp

@[simp, grind =] lemma succEquiv_apply_apply (g : Fin m → CodeLayer ι m r)
    (ε : Fin (r + 1) → Fin m) : succEquiv ι m r g ε = g (ε 0) (Fin.tail ε) := rfl

@[simp, grind =] lemma child_succEquiv (g : Fin m → CodeLayer ι m r) (i : Fin m) :
    (succEquiv ι m r g).child i = g i := by ext ε; simp

/-- Subtree restriction $\gamma^{(\epsilon)} \in \Omega_{r+1}(\iota, m)$ of a layer of depth
$p + r$ along a prefix path $\epsilon : \mathrm{Fin}\,p \to \mathrm{Fin}\,m$. -/
def subtree (w : CodeLayer ι m (p + r)) (ε : Fin p → Fin m) : CodeLayer ι m r :=
  ⟨fun δ ↦ w (Fin.append ε δ)⟩

lemma subtree_def (w : CodeLayer ι m (p + r)) (ε : Fin p → Fin m) :
    w.subtree ε = ⟨fun δ ↦ w (Fin.append ε δ)⟩ := rfl

@[simp, grind =] lemma subtree_apply (w : CodeLayer ι m (p + r)) (ε : Fin p → Fin m)
    (δ : Fin r → Fin m) : w.subtree ε δ = w (Fin.append ε δ) := rfl

@[simp, grind =] lemma subtree_const (m p r : ℕ) (a : ι) (ε : Fin p → Fin m) :
    (const m (p + r) a).subtree ε = const m r a := rfl

/-- Reindexing of a `CodeLayer` along a depth equality `r₁ = r₂`. -/
def reindex {r₁ r₂ : ℕ} (hr : r₁ = r₂) (w : CodeLayer ι m r₁) : CodeLayer ι m r₂ :=
  ⟨fun ε ↦ w (ε ∘ Fin.cast hr)⟩

lemma reindex_def {r₁ r₂ : ℕ} (hr : r₁ = r₂) (w : CodeLayer ι m r₁) :
    w.reindex hr = ⟨fun ε ↦ w (ε ∘ Fin.cast hr)⟩ := rfl

@[simp, grind =] lemma reindex_apply {r₁ r₂ : ℕ} (hr : r₁ = r₂) (w : CodeLayer ι m r₁)
    (ε : Fin r₂ → Fin m) : w.reindex hr ε = w (ε ∘ Fin.cast hr) := rfl

@[simp] lemma reindex_rfl (w : CodeLayer ι m r) : w.reindex rfl = w := rfl

@[simp, grind =] lemma reindex_reindex {r₁ r₂ r₃ : ℕ} (h₁₂ : r₁ = r₂) (h₂₃ : r₂ = r₃)
    (w : CodeLayer ι m r₁) : (w.reindex h₁₂).reindex h₂₃ = w.reindex (h₁₂.trans h₂₃) := by
  subst h₁₂; subst h₂₃; rfl

/-- In the classical unary case $m = 1$, each tree code layer $\Omega_{r+1}(\iota, 1)$ is
canonically equivalent to the alphabet $\iota$. -/
@[simps] def equivUnary (ι : Type*) (r : ℕ) : CodeLayer ι 1 r ≃ ι where
  toFun w := w (fun _ ↦ 0)
  invFun a := const 1 r a
  left_inv w := ext fun ε ↦ congr_arg w (funext fun i ↦ Subsingleton.elim 0 (ε i))
  right_inv _ := rfl

end CodeLayer

/-- Exact cardinality of the depth-$r$ tree code layer over a finite alphabet $\iota$:
$|\Omega_{r+1}(\iota, m)| = |\iota|^{m^r}$. -/
@[simp, grind =] theorem card_codeLayer {ι : Type*} [Fintype ι] (m r : ℕ) :
    Fintype.card (CodeLayer ι m r) = Fintype.card ι ^ (m ^ r) := by
  rw [Fintype.card_congr (CodeLayer.equivFun ι m r)]
  simp

end CodeLayers

section CodePrefixes

variable {ι : Type*} {m k p q : ℕ}

/-- Depth-$k$ tree code prefix space ${}_k\Omega(\iota, m) = \prod_{r \in \mathrm{Fin}\,k}
\Omega_{r+1}(\iota, m)$, bundling layers $(\alpha_0, \dots, \alpha_{k-1})$. -/
structure CodePrefix (ι : Type*) (m k : ℕ) where
  /-- Assignment sending each depth `r : Fin k` to its tree layer in `CodeLayer ι m r`. -/
  layer : ∀ r : Fin k, CodeLayer ι m r

namespace CodePrefix

@[ext] lemma ext {α β : CodePrefix ι m k} (h : ∀ r : Fin k, α.layer r = β.layer r) : α = β := by
  rcases α with ⟨_⟩; rcases β with ⟨_⟩; exact congr_arg mk (funext h)

@[simp] lemma mk_layer (g : ∀ r : Fin k, CodeLayer ι m r) (r : Fin k) : (mk g).layer r = g r := rfl

/-- Canonical equivalence between `CodePrefix ι m k` and `∀ r : Fin k, CodeLayer ι m r`. -/
@[simps] def equivPi (ι : Type*) (m k : ℕ) : CodePrefix ι m k ≃ ∀ r : Fin k, CodeLayer ι m r where
  toFun α := α.layer
  invFun g := ⟨g⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Constant code prefix of depth `k` assigning `a : ι` to every node of every layer. -/
def const (m k : ℕ) (a : ι) : CodePrefix ι m k := ⟨fun r ↦ CodeLayer.const m r a⟩

lemma const_def (m k : ℕ) (a : ι) : const m k a = ⟨fun r ↦ CodeLayer.const m r a⟩ := rfl

@[simp, grind =] lemma const_layer (m k : ℕ) (a : ι) (r : Fin k) :
    (const m k a).layer r = CodeLayer.const m r a := rfl

/-- Unique empty code prefix at depth `0`. -/
def empty (ι : Type*) (m : ℕ) : CodePrefix ι m 0 := ⟨fun r ↦ r.elim0⟩

lemma empty_def (ι : Type*) (m : ℕ) : empty ι m = ⟨fun r ↦ r.elim0⟩ := rfl

/-- At depth `0`, `CodePrefix ι m 0` has a unique empty element. -/
instance instUniqueZero : Unique (CodePrefix ι m 0) where
  default := empty ι m
  uniq _ := ext fun r ↦ r.elim0

/-- Inhabited instance on `CodePrefix` induced by `[Inhabited ι]`. -/
instance instInhabited [Inhabited ι] : Inhabited (CodePrefix ι m k) := ⟨const m k default⟩

/-- Nonempty instance on `CodePrefix` induced by `[Nonempty ι]`. -/
instance instNonempty [Nonempty ι] : Nonempty (CodePrefix ι m k) :=
  Nonempty.map (const m k) ‹Nonempty ι›

/-- Decidable equality on `CodePrefix` induced by `[DecidableEq ι]`. -/
@[instance_reducible] def instDecidableEq [DecidableEq ι] : DecidableEq (CodePrefix ι m k) :=
  (equivPi ι m k).decidableEq
attribute [instance] instDecidableEq

/-- Finiteness of `CodePrefix` over a finite alphabet `[Finite ι]`. -/
instance instFinite [Finite ι] : Finite (CodePrefix ι m k) :=
  Finite.of_equiv (∀ r : Fin k, CodeLayer ι m r) (equivPi ι m k).symm

/-- `Fintype` structure on `CodePrefix` induced by `[Fintype ι]`. -/
instance instFintype [Fintype ι] : Fintype (CodePrefix ι m k) :=
  Fintype.ofEquiv (∀ r : Fin k, CodeLayer ι m r) (equivPi ι m k).symm

/-- Canonical equivalence between depth-$1$ prefixes ${}_1\Omega(\iota, m)$ and $\iota$. -/
@[simps] def oneEquiv (ι : Type*) (m : ℕ) : CodePrefix ι m 1 ≃ ι where
  toFun α := α.layer 0 Fin.elim0
  invFun a := const m 1 a
  left_inv α := ext fun r ↦ by
    rcases Fin.eq_zero r with rfl
    exact CodeLayer.ext fun _ ↦ congr_arg (α.layer 0) (funext fun j ↦ j.elim0)
  right_inv _ := rfl

/-- Singleton depth-$1$ prefix determined by a root symbol `a : ι`. -/
def singleton (m : ℕ) (a : ι) : CodePrefix ι m 1 := const m 1 a

lemma singleton_def (m : ℕ) (a : ι) : singleton m a = const m 1 a := rfl

@[simp, grind =] lemma singleton_layer (m : ℕ) (a : ι) (r : Fin 1) :
    (singleton m a).layer r = CodeLayer.const m r a := rfl

/-- Appending a bottom layer `γ : CodeLayer ι m k` to `α : CodePrefix ι m k` to form
$\alpha \widehat{\;}\gamma \in {}_{k+1}\Omega(\iota, m)$. -/
def snoc (α : CodePrefix ι m k) (γ : CodeLayer ι m k) : CodePrefix ι m (k + 1) :=
  ⟨Fin.snoc α.layer γ⟩

lemma snoc_def (α : CodePrefix ι m k) (γ : CodeLayer ι m k) :
    α.snoc γ = ⟨Fin.snoc α.layer γ⟩ := rfl

@[simp, grind =] lemma snoc_layer_castSucc (α : CodePrefix ι m k) (γ : CodeLayer ι m k)
    (r : Fin k) : (α.snoc γ).layer r.castSucc = α.layer r := by simp [snoc]

@[simp, grind =] lemma snoc_layer_last (α : CodePrefix ι m k) (γ : CodeLayer ι m k) :
    (α.snoc γ).layer (Fin.last k) = γ := by simp [snoc]

/-- Initial depth-$k$ prefix obtained by dropping the bottom layer of a depth-$(k + 1)$ prefix. -/
def init (α : CodePrefix ι m (k + 1)) : CodePrefix ι m k := ⟨fun r ↦ α.layer r.castSucc⟩

lemma init_def (α : CodePrefix ι m (k + 1)) : α.init = ⟨fun r ↦ α.layer r.castSucc⟩ := rfl

@[simp, grind =] lemma init_layer (α : CodePrefix ι m (k + 1)) (r : Fin k) :
    α.init.layer r = α.layer r.castSucc := rfl

@[simp, grind =] lemma init_snoc (α : CodePrefix ι m k) (γ : CodeLayer ι m k) :
    (α.snoc γ).init = α := by apply ext; intro r; simp

@[simp, grind =] lemma snoc_init_last (α : CodePrefix ι m (k + 1)) :
    α.init.snoc (α.layer (Fin.last k)) = α := by
  apply ext; intro r; refine Fin.lastCases ?_ (fun r ↦ ?_) r <;> simp

/-- Bottom-up decomposition equivalence
$({}_k\Omega(\iota, m) \times \Omega_{k+1}(\iota, m)) \simeq {}_{k+1}\Omega(\iota, m)$. -/
@[simps] def snocEquiv (ι : Type*) (m k : ℕ) :
    (CodePrefix ι m k × CodeLayer ι m k) ≃ CodePrefix ι m (k + 1) where
  toFun p := p.1.snoc p.2
  invFun α := (α.init, α.layer (Fin.last k))
  left_inv p := Prod.ext (init_snoc p.1 p.2) (snoc_layer_last p.1 p.2)
  right_inv α := snoc_init_last α

/-- Root symbol $\alpha_{\mathrm{root}} = \alpha_0(\emptyset) \in \iota$ of a nonempty prefix
$\alpha \in {}_{k+1}\Omega(\iota, m)$. -/
def rootSymbol (α : CodePrefix ι m (k + 1)) : ι := α.layer 0 Fin.elim0

lemma rootSymbol_def (α : CodePrefix ι m (k + 1)) : α.rootSymbol = α.layer 0 Fin.elim0 := rfl

@[simp] lemma rootSymbol_mk (g : ∀ r : Fin (k + 1), CodeLayer ι m r) :
    (mk g).rootSymbol = g 0 Fin.elim0 := rfl

@[simp, grind =] lemma rootSymbol_singleton (m : ℕ) (a : ι) : (singleton m a).rootSymbol = a := rfl

@[simp, grind =] lemma rootSymbol_const (m k : ℕ) (a : ι) :
    (const m (k + 1) a).rootSymbol = a := rfl

/-- The $i$-th child prefix $\alpha(i) \in {}_k\Omega(\iota, m)$ of $\alpha \in
{}_{k+1}\Omega(\iota, m)$ along branch $i \in \mathrm{Fin}\,m$, with $r$-th layer
$(\alpha_{r+1})^{(i)}$. -/
def child (α : CodePrefix ι m (k + 1)) (i : Fin m) : CodePrefix ι m k :=
  ⟨fun r ↦ (α.layer r.succ).child i⟩

lemma child_def (α : CodePrefix ι m (k + 1)) (i : Fin m) :
    α.child i = ⟨fun r ↦ (α.layer r.succ).child i⟩ := rfl

@[simp, grind =] lemma child_layer (α : CodePrefix ι m (k + 1)) (i : Fin m) (r : Fin k) :
    (α.child i).layer r = (α.layer r.succ).child i := rfl

lemma child_layer_apply (α : CodePrefix ι m (k + 1)) (i : Fin m) (r : Fin k)
    (ε : Fin r → Fin m) : (α.child i).layer r ε = α.layer r.succ (Fin.cons i ε) := rfl

@[simp, grind =] lemma child_const (m k : ℕ) (a : ι) (i : Fin m) :
    (const m (k + 1) a).child i = const m k a := rfl

/-- Top-down constructor assembling a root symbol `a : ι` and an `m`-tuple of depth-`k` child
prefixes `β : Fin m → CodePrefix ι m k` into `CodePrefix ι m (k + 1)`. -/
def cons (a : ι) (β : Fin m → CodePrefix ι m k) : CodePrefix ι m (k + 1) :=
  ⟨Fin.cases (motive := fun r : Fin (k + 1) ↦ CodeLayer ι m r) (CodeLayer.const m 0 a)
    (fun r ↦ CodeLayer.succEquiv ι m r (fun i ↦ (β i).layer r))⟩

lemma cons_def (a : ι) (β : Fin m → CodePrefix ι m k) :
    cons a β = ⟨Fin.cases (motive := fun r : Fin (k + 1) ↦ CodeLayer ι m r) (CodeLayer.const m 0 a)
      (fun r ↦ CodeLayer.succEquiv ι m r (fun i ↦ (β i).layer r))⟩ := rfl

@[simp, grind =] lemma rootSymbol_cons (a : ι) (β : Fin m → CodePrefix ι m k) :
    (cons a β).rootSymbol = a := rfl

@[simp, grind =] lemma cons_layer_zero (a : ι) (β : Fin m → CodePrefix ι m k) :
    (cons a β).layer 0 = CodeLayer.const m 0 a := rfl

@[simp, grind =] lemma cons_layer_succ (a : ι) (β : Fin m → CodePrefix ι m k) (r : Fin k) :
    (cons a β).layer r.succ = CodeLayer.succEquiv ι m r (fun i ↦ (β i).layer r) := rfl

@[simp, grind =] lemma child_cons (a : ι) (β : Fin m → CodePrefix ι m k) (i : Fin m) :
    (cons a β).child i = β i := by apply ext; intro r; simp

@[simp, grind =] lemma cons_rootSymbol_child (α : CodePrefix ι m (k + 1)) :
    cons α.rootSymbol α.child = α := by
  refine ext fun r ↦ Fin.cases ?_ (fun r ↦ ?_) r
  · rw [cons_layer_zero]
    exact CodeLayer.ext fun _ ↦ congr_arg (α.layer 0) (funext fun j ↦ j.elim0)
  · rw [cons_layer_succ]
    exact CodeLayer.ext fun _ ↦ by simp

/-- Top-down equivalence $(\iota \times (\mathrm{Fin}\,m \to {}_k\Omega(\iota, m))) \simeq
{}_{k+1}\Omega(\iota, m)$. -/
@[simps] def consEquiv (ι : Type*) (m k : ℕ) :
    (ι × (Fin m → CodePrefix ι m k)) ≃ CodePrefix ι m (k + 1) where
  toFun p := cons p.1 p.2
  invFun α := (α.rootSymbol, α.child)
  left_inv p := Prod.ext (rootSymbol_cons p.1 p.2) (funext (child_cons p.1 p.2))
  right_inv α := cons_rootSymbol_child α

/-- Top-$p$ truncation $\alpha|_p \in {}_p\Omega(\iota, m)$ of $\alpha \in
{}_{p+q}\Omega(\iota, m)$, retaining layers $0, \dots, p - 1$. -/
def truncate (α : CodePrefix ι m (p + q)) : CodePrefix ι m p :=
  ⟨fun r ↦ α.layer (Fin.castAdd q r)⟩

lemma truncate_def (α : CodePrefix ι m (p + q)) :
    α.truncate = ⟨fun r ↦ α.layer (Fin.castAdd q r)⟩ := rfl

@[simp, grind =] lemma truncate_layer (α : CodePrefix ι m (p + q)) (r : Fin p) :
    α.truncate.layer r = α.layer (Fin.castAdd q r) := rfl

@[simp, grind =] lemma truncate_snoc (α : CodePrefix ι m k) (γ : CodeLayer ι m k) :
    (α.snoc γ : CodePrefix ι m (k + 1)).truncate = α :=
  ext fun r ↦ snoc_layer_castSucc α γ r

/-- Subtree prefix $\alpha(\epsilon) \in {}_q\Omega(\iota, m)$ of $\alpha \in
{}_{p+q}\Omega(\iota, m)$ rooted at $\epsilon : \mathrm{Fin}\,p \to \mathrm{Fin}\,m$, with $r$-th
layer $(\alpha_{p+r})^{(\epsilon)}$. -/
def subtree (α : CodePrefix ι m (p + q)) (ε : Fin p → Fin m) : CodePrefix ι m q :=
  ⟨fun r ↦ (α.layer (Fin.natAdd p r)).subtree ε⟩

lemma subtree_def (α : CodePrefix ι m (p + q)) (ε : Fin p → Fin m) :
    α.subtree ε = ⟨fun r ↦ (α.layer (Fin.natAdd p r)).subtree ε⟩ := rfl

@[simp, grind =] lemma subtree_layer (α : CodePrefix ι m (p + q)) (ε : Fin p → Fin m) (r : Fin q) :
    (α.subtree ε).layer r = (α.layer (Fin.natAdd p r)).subtree ε := rfl

lemma subtree_layer_apply (α : CodePrefix ι m (p + q)) (ε : Fin p → Fin m) (r : Fin q)
    (δ : Fin r → Fin m) :
    (α.subtree ε).layer r δ = α.layer (Fin.natAdd p r) (Fin.append ε δ) := rfl

@[simp, grind =] lemma subtree_snoc (α : CodePrefix ι m k) (γ : CodeLayer ι m k)
    (ε : Fin k → Fin m) :
    ((α.snoc γ : CodePrefix ι m (k + 1)).subtree ε : CodePrefix ι m 1) =
      singleton m (γ ε) := by
  refine ext fun r ↦ ?_
  rcases Fin.eq_zero r with rfl
  refine CodeLayer.ext fun δ ↦ ?_
  have hlast : Fin.natAdd k (0 : Fin 1) = Fin.last k := by ext; simp [Fin.val_natAdd]
  have hsnoc : ∀ (s : Fin (k + 1)) (hs : s = Fin.last k) (η : Fin s → Fin m),
      (α.snoc γ).layer s η = γ (η ∘ Fin.cast (congr_arg Fin.val hs).symm) := by
    rintro _ rfl η; simp
  exact (hsnoc (Fin.natAdd k 0) hlast (Fin.append ε δ)).trans
    (congr_arg γ (funext fun j ↦ Fin.append_left ε δ j))

/-- Grafted prefix $\alpha \triangleleft \beta \in {}_{p+q}\Omega(\iota, m)$ assembling a top
depth-$p$ prefix $\alpha$ and leaf depth-$q$ prefixes
$(\beta_\epsilon)_{\epsilon : [p] \to [m]}$. -/
def graft (α : CodePrefix ι m p) (β : (Fin p → Fin m) → CodePrefix ι m q) :
    CodePrefix ι m (p + q) :=
  ⟨Fin.addCases (fun r ↦ α.layer r)
    (fun r ↦ ⟨fun γ ↦ (β (fun j ↦ γ (Fin.castAdd r j))).layer r (fun j ↦ γ (Fin.natAdd p j))⟩)⟩

lemma graft_def (α : CodePrefix ι m p) (β : (Fin p → Fin m) → CodePrefix ι m q) :
    α.graft β = ⟨Fin.addCases (fun r ↦ α.layer r)
      (fun r ↦ ⟨fun γ ↦ (β (fun j ↦ γ (Fin.castAdd r j))).layer r
        (fun j ↦ γ (Fin.natAdd p j))⟩)⟩ := rfl

@[simp, grind =] lemma graft_layer_castAdd (α : CodePrefix ι m p)
    (β : (Fin p → Fin m) → CodePrefix ι m q) (r : Fin p) :
    (α.graft β).layer (Fin.castAdd q r) = α.layer r := by simp [graft]

@[simp, grind =] lemma graft_layer_natAdd (α : CodePrefix ι m p)
    (β : (Fin p → Fin m) → CodePrefix ι m q) (r : Fin q) :
    (α.graft β).layer (Fin.natAdd p r) =
      ⟨fun γ ↦ (β (fun j ↦ γ (Fin.castAdd r j))).layer r (fun j ↦ γ (Fin.natAdd p j))⟩ := by
  simp [graft]

@[simp, grind =] lemma truncate_graft (α : CodePrefix ι m p)
    (β : (Fin p → Fin m) → CodePrefix ι m q) : (α.graft β).truncate = α := by
  apply ext; intro r; simp

@[simp, grind =] lemma subtree_graft (α : CodePrefix ι m p)
    (β : (Fin p → Fin m) → CodePrefix ι m q) (ε : Fin p → Fin m) :
    (α.graft β).subtree ε = β ε := by apply ext; intro r; ext δ; simp [subtree, graft]

@[simp, grind =] lemma graft_truncate_subtree (α : CodePrefix ι m (p + q)) :
    graft α.truncate α.subtree = α := by
  apply ext; intro r; refine Fin.addCases (fun r ↦ ?_) (fun r ↦ ?_) r
  · simp [graft, truncate]
  · ext γ; simp [graft, subtree, Fin.append_castAdd_natAdd]

/-- Reindexing of a `CodePrefix` along a depth equality `k₁ = k₂`. -/
def reindex {k₁ k₂ : ℕ} (hk : k₁ = k₂) (α : CodePrefix ι m k₁) : CodePrefix ι m k₂ :=
  ⟨fun r ↦ (α.layer (Fin.cast hk.symm r)).reindex (by simp)⟩

lemma reindex_def {k₁ k₂ : ℕ} (hk : k₁ = k₂) (α : CodePrefix ι m k₁) :
    α.reindex hk = ⟨fun r ↦ (α.layer (Fin.cast hk.symm r)).reindex (by simp)⟩ := rfl

@[simp, grind =] lemma reindex_layer_apply {k₁ k₂ : ℕ} (hk : k₁ = k₂) (α : CodePrefix ι m k₁)
    (r : Fin k₂) (ε : Fin r → Fin m) :
    (α.reindex hk).layer r ε = α.layer (Fin.cast hk.symm r) (ε ∘ Fin.cast (by simp)) := rfl

@[simp] lemma reindex_rfl (α : CodePrefix ι m k) : α.reindex rfl = α := rfl

@[simp, grind =] lemma reindex_reindex {k₁ k₂ k₃ : ℕ} (h₁₂ : k₁ = k₂) (h₂₃ : k₂ = k₃)
    (α : CodePrefix ι m k₁) : (α.reindex h₁₂).reindex h₂₃ = α.reindex (h₁₂.trans h₂₃) := by
  subst h₁₂; subst h₂₃; rfl

lemma layer_reindex_eq {k₁ k₂ : ℕ} (hk : k₁ = k₂) (α : CodePrefix ι m k₁)
    (r₁ : Fin k₁) (r₂ : Fin k₂) (hr : (r₁ : ℕ) = r₂) (ε : Fin r₂ → Fin m) :
    (α.reindex hk).layer r₂ ε = α.layer r₁ (ε ∘ Fin.cast hr) := by
  subst hk; cases Fin.ext hr.symm; rfl

@[simp, grind =] lemma graft_zero_reindex (α : CodePrefix ι m 0)
    (β : (Fin 0 → Fin m) → CodePrefix ι m q) :
    (α.graft β).reindex (Nat.zero_add q) = β Fin.elim0 := by
  refine ext fun r ↦ CodeLayer.ext fun δ ↦ ?_
  rw [layer_reindex_eq (Nat.zero_add q) (α.graft β) (Fin.natAdd 0 r) r (Nat.zero_add r)]
  simp only [graft_layer_natAdd, CodeLayer.coe_mk, Function.comp_apply]
  have hcast : (fun j : Fin 0 ↦ δ (Fin.cast (Nat.zero_add r) (Fin.castAdd r j))) = Fin.elim0 :=
    funext fun j ↦ j.elim0
  rw [hcast]
  refine congr_arg ((β Fin.elim0).layer r) (funext fun j ↦ congr_arg δ (Fin.ext ?_))
  simp [Fin.val_natAdd]

@[simp, grind =] lemma rootSymbol_graft_reindex (α : CodePrefix ι m (p + 1))
    (β : (Fin (p + 1) → Fin m) → CodePrefix ι m q) :
    ((α.graft β).reindex (Nat.succ_add p q)).rootSymbol = α.rootSymbol := by
  have hl := layer_reindex_eq (Nat.succ_add p q) (α.graft β)
    (Fin.castAdd q (0 : Fin (p + 1))) 0 rfl Fin.elim0
  refine hl.trans ?_
  rw [graft_layer_castAdd]
  exact congr_arg (α.layer 0) (funext fun j ↦ j.elim0)

@[simp, grind =] lemma child_graft_reindex (α : CodePrefix ι m (p + 1))
    (β : (Fin (p + 1) → Fin m) → CodePrefix ι m q) (i : Fin m) :
    ((α.graft β).reindex (Nat.succ_add p q)).child i =
      (α.child i).graft (fun ε ↦ β (Fin.cons i ε)) := by
  refine ext fun r ↦ Fin.addCases (fun r ↦ ?_) (fun r ↦ ?_) r
  · ext γ
    rw [child_layer_apply, layer_reindex_eq (Nat.succ_add p q) (α.graft β)
      (Fin.castAdd q r.succ) (Fin.castAdd q r).succ rfl]
    simp [graft]
  · ext γ
    rw [child_layer_apply]
    have hr : ((Fin.natAdd (p + 1) r : Fin (p + 1 + q)) : ℕ) = (Fin.natAdd p r).succ := by
      simp only [Fin.val_natAdd, Fin.val_succ]; omega
    rw [layer_reindex_eq (Nat.succ_add p q) (α.graft β) (Fin.natAdd (p + 1) r)
      (Fin.natAdd p r).succ hr]
    simp only [graft_layer_natAdd, CodeLayer.coe_mk, Function.comp_apply]
    have hpre : (fun j : Fin (p + 1) ↦ (Fin.cons i γ : Fin (p + r + 1) → Fin m)
        (Fin.cast hr (Fin.castAdd r j))) =
        Fin.cons i (fun j : Fin p ↦ γ (Fin.castAdd r j)) := by
      ext j; refine Fin.cases ?_ (fun j ↦ ?_) j <;> rfl
    rw [hpre]
    refine congr_arg ((β _).layer r) (funext fun j ↦ ?_)
    have hidx : Fin.cast hr (Fin.natAdd (p + 1) j) = (Fin.natAdd p j).succ := by
      ext; simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_succ]; omega
    rw [hidx, Fin.cons_succ]

/-- In the classical unary case $m = 1$, the depth-$k$ prefix space ${}_k\Omega(\iota, 1)$ is
canonically equivalent to finite words $\mathrm{Fin}\,k \to \iota$. -/
@[simps] def equivUnary (ι : Type*) (k : ℕ) : CodePrefix ι 1 k ≃ (Fin k → ι) where
  toFun α r := CodeLayer.equivUnary ι r (α.layer r)
  invFun w := ⟨fun r ↦ (CodeLayer.equivUnary ι r).symm (w r)⟩
  left_inv α := ext fun r ↦ (CodeLayer.equivUnary ι r).symm_apply_apply (α.layer r)
  right_inv w := funext fun r ↦ (CodeLayer.equivUnary ι r).apply_symm_apply (w r)

lemma equivUnary_zero_eq_rootSymbol (α : CodePrefix ι 1 (k + 1)) :
    equivUnary ι (k + 1) α 0 = α.rootSymbol :=
  congr_arg (α.layer 0) (Subsingleton.elim _ _)

@[simp, grind =] lemma equivUnary_child_zero (α : CodePrefix ι 1 (k + 1)) :
    equivUnary ι k (α.child 0) = Fin.tail (equivUnary ι (k + 1) α) := by
  ext r
  simp only [equivUnary_apply, CodeLayer.equivUnary_apply, child_layer, CodeLayer.child_apply,
    Fin.tail]
  exact congr_arg (α.layer r.succ) (Subsingleton.elim _ _)

end CodePrefix

/-- Product cardinality formula for depth-$k$ tree code prefixes over a finite alphabet $\iota$:
$|{}_k\Omega(\iota, m)| = \prod_{r \in \mathrm{Fin}\,k} |\iota|^{m^r}$. -/
theorem card_codePrefix {ι : Type*} [Fintype ι] (m k : ℕ) :
    Fintype.card (CodePrefix ι m k) = ∏ r : Fin k, Fintype.card ι ^ (m ^ (r : ℕ)) := by
  rw [Fintype.card_congr (CodePrefix.equivPi ι m k), Fintype.card_pi]
  simp_rw [card_codeLayer]

/-- Summed-exponent cardinality formula for depth-$k$ tree code prefixes over a finite alphabet
$\iota$: $|{}_k\Omega(\iota, m)| = |\iota|^{\sum_{r \in \mathrm{Fin}\,k} m^r}$. -/
@[simp, grind =] theorem card_codePrefix_eq_pow_sum {ι : Type*} [Fintype ι] (m k : ℕ) :
    Fintype.card (CodePrefix ι m k) = Fintype.card ι ^ (∑ r : Fin k, m ^ (r : ℕ)) := by
  rw [card_codePrefix, ← Finset.prod_pow_eq_pow_sum]

end CodePrefixes

section InfiniteCodeSpace

variable {ι : Type*} {m k p : ℕ}

/-- Finite tree word space $\Omega_<(\iota, m) = \bigsqcup_{k \in \mathbb{N}} {}_k\Omega(\iota, m)$
bundling a nonnegative depth $k \in \mathbb{N}$ and a depth-$k$ prefix. -/
structure CodeWord (ι : Type*) (m : ℕ) where
  /-- Depth $k \in \mathbb{N}$ of the finite tree word. -/
  depth : ℕ
  /-- Underlying code prefix in `CodePrefix ι m depth`. -/
  toPrefix : CodePrefix ι m depth

namespace CodeWord

@[simp] lemma mk_depth (k : ℕ) (α : CodePrefix ι m k) : (mk k α).depth = k := rfl

@[simp] lemma mk_toPrefix (k : ℕ) (α : CodePrefix ι m k) : (mk k α).toPrefix = α := rfl

/-- Canonical equivalence between `CodeWord ι m` and `Σ k : ℕ, CodePrefix ι m k`. -/
@[simps] def equivSigma (ι : Type*) (m : ℕ) : CodeWord ι m ≃ Σ k : ℕ, CodePrefix ι m k where
  toFun w := ⟨w.depth, w.toPrefix⟩
  invFun s := ⟨s.1, s.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Inhabited instance on `CodeWord` witnessed by the depth-$0$ empty prefix. -/
instance instInhabited : Inhabited (CodeWord ι m) := ⟨⟨0, CodePrefix.empty ι m⟩⟩

/-- Unconditional `Nonempty` instance on `CodeWord` witnessed by the depth-$0$ empty prefix. -/
instance instNonempty : Nonempty (CodeWord ι m) := ⟨⟨0, CodePrefix.empty ι m⟩⟩

/-- Decidable equality on `CodeWord` induced by `[DecidableEq ι]`. -/
@[instance_reducible] def instDecidableEq [DecidableEq ι] : DecidableEq (CodeWord ι m) :=
  (equivSigma ι m).decidableEq
attribute [instance] instDecidableEq

end CodeWord

/-- Infinite $m$-ary tree code space $\Omega(\iota, m) = \prod_{r \in \mathbb{N}}
\Omega_{r+1}(\iota, m)$ over alphabet $\iota$. -/
structure CodeSpace (ι : Type*) (m : ℕ) where
  /-- Infinite sequence of tree layers `∀ r : ℕ, CodeLayer ι m r`. -/
  layer : ∀ r : ℕ, CodeLayer ι m r

namespace CodeSpace

@[ext] lemma ext {ω₁ ω₂ : CodeSpace ι m} (h : ∀ r : ℕ, ω₁.layer r = ω₂.layer r) : ω₁ = ω₂ := by
  rcases ω₁ with ⟨_⟩; rcases ω₂ with ⟨_⟩; exact congr_arg mk (funext h)

@[simp] lemma mk_layer (g : ∀ r : ℕ, CodeLayer ι m r) (r : ℕ) : (mk g).layer r = g r := rfl

/-- Canonical equivalence between `CodeSpace ι m` and `∀ r : ℕ, CodeLayer ι m r`. -/
@[simps] def equivPi (ι : Type*) (m : ℕ) : CodeSpace ι m ≃ ∀ r : ℕ, CodeLayer ι m r where
  toFun ω := ω.layer
  invFun g := ⟨g⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Constant infinite tree code assigning `a : ι` to every node at every depth. -/
def const (m : ℕ) (a : ι) : CodeSpace ι m := ⟨fun r ↦ CodeLayer.const m r a⟩

lemma const_def (m : ℕ) (a : ι) : const m a = ⟨fun r ↦ CodeLayer.const m r a⟩ := rfl

@[simp, grind =] lemma const_layer (m : ℕ) (a : ι) (r : ℕ) :
    (const m a).layer r = CodeLayer.const m r a := rfl

/-- Inhabited instance on `CodeSpace` induced by `[Inhabited ι]`. -/
instance instInhabited [Inhabited ι] : Inhabited (CodeSpace ι m) := ⟨const m default⟩

/-- Nonempty instance on `CodeSpace` induced by `[Nonempty ι]`. -/
instance instNonempty [Nonempty ι] : Nonempty (CodeSpace ι m) :=
  Nonempty.map (const m) ‹Nonempty ι›

/-- Root symbol $\omega_0(\emptyset) \in \iota$ of an infinite tree code $\omega \in
\Omega(\iota, m)$. -/
def rootSymbol (ω : CodeSpace ι m) : ι := ω.layer 0 Fin.elim0

lemma rootSymbol_def (ω : CodeSpace ι m) : ω.rootSymbol = ω.layer 0 Fin.elim0 := rfl

@[simp] lemma rootSymbol_mk (g : ∀ r : ℕ, CodeLayer ι m r) :
    (mk g).rootSymbol = g 0 Fin.elim0 := rfl

@[simp, grind =] lemma rootSymbol_const (m : ℕ) (a : ι) : (const m a).rootSymbol = a := rfl

/-- Branch shift $\omega(i) \in \Omega(\iota, m)$ of an infinite code $\omega$ along branch
$i \in \mathrm{Fin}\,m$, with $r$-th layer $(\omega_{r+1})^{(i)}$. -/
def child (ω : CodeSpace ι m) (i : Fin m) : CodeSpace ι m := ⟨fun r ↦ (ω.layer (r + 1)).child i⟩

lemma child_def (ω : CodeSpace ι m) (i : Fin m) :
    ω.child i = ⟨fun r ↦ (ω.layer (r + 1)).child i⟩ := rfl

@[simp, grind =] lemma child_layer (ω : CodeSpace ι m) (i : Fin m) (r : ℕ) :
    (ω.child i).layer r = (ω.layer (r + 1)).child i := rfl

lemma child_layer_apply (ω : CodeSpace ι m) (i : Fin m) (r : ℕ) (ε : Fin r → Fin m) :
    (ω.child i).layer r ε = ω.layer (r + 1) (Fin.cons i ε) := rfl

@[simp, grind =] lemma child_const (m : ℕ) (a : ι) (i : Fin m) : (const m a).child i = const m a :=
  rfl

/-- Subtree shift $\omega(\epsilon) \in \Omega(\iota, m)$ of an infinite code $\omega$ along a
finite path $\epsilon : \mathrm{Fin}\,p \to \mathrm{Fin}\,m$, with $r$-th layer
$(\omega_{p+r})^{(\epsilon)}$. -/
def subtree (ω : CodeSpace ι m) (ε : Fin p → Fin m) : CodeSpace ι m :=
  ⟨fun r ↦ (ω.layer (p + r)).subtree ε⟩

lemma subtree_def (ω : CodeSpace ι m) (ε : Fin p → Fin m) :
    ω.subtree ε = ⟨fun r ↦ (ω.layer (p + r)).subtree ε⟩ := rfl

@[simp, grind =] lemma subtree_layer (ω : CodeSpace ι m) (ε : Fin p → Fin m) (r : ℕ) :
    (ω.subtree ε).layer r = (ω.layer (p + r)).subtree ε := rfl

lemma subtree_layer_apply (ω : CodeSpace ι m) (ε : Fin p → Fin m) (r : ℕ) (δ : Fin r → Fin m) :
    (ω.subtree ε).layer r δ = ω.layer (p + r) (Fin.append ε δ) := rfl

@[simp, grind =] lemma subtree_const (m : ℕ) (a : ι) (ε : Fin p → Fin m) :
    (const m a).subtree ε = const m a := rfl

/-- Depth-$k$ prefix truncation $\omega|_k \in {}_k\Omega(\iota, m)$ of $\omega \in
\Omega(\iota, m)$. -/
def prefixOf (ω : CodeSpace ι m) (k : ℕ) : CodePrefix ι m k := ⟨fun r ↦ ω.layer r⟩

lemma prefixOf_def (ω : CodeSpace ι m) (k : ℕ) : ω.prefixOf k = ⟨fun r ↦ ω.layer r⟩ := rfl

@[simp, grind =] lemma prefixOf_layer (ω : CodeSpace ι m) (k : ℕ) (r : Fin k) :
    (ω.prefixOf k).layer r = ω.layer r := rfl

@[simp, grind =] lemma prefixOf_const (m : ℕ) (a : ι) (k : ℕ) :
    (const m a).prefixOf k = CodePrefix.const m k a := rfl

@[simp, grind =] lemma rootSymbol_prefixOf (ω : CodeSpace ι m) (k : ℕ) :
    (ω.prefixOf (k + 1)).rootSymbol = ω.rootSymbol := rfl

/-- Branch shifts commute with prefix truncation: $\omega(i)|_k = (\omega|_{k+1})(i)$. -/
@[simp, grind =] lemma prefixOf_child (ω : CodeSpace ι m) (i : Fin m) (k : ℕ) :
    (ω.child i).prefixOf k = (ω.prefixOf (k + 1)).child i := rfl

/-- Subtree shifts commute with prefix truncation:
$\omega(\epsilon)|_q = (\omega|_{p+q})(\epsilon)$. -/
@[simp, grind =] lemma prefixOf_subtree (ω : CodeSpace ι m) (ε : Fin p → Fin m) (q : ℕ) :
    (ω.subtree ε).prefixOf q = (ω.prefixOf (p + q)).subtree ε := rfl

/-- In the classical unary case $m = 1$, the infinite tree code space $\Omega(\iota, 1)$ is
canonically equivalent to infinite sequences $\mathbb{N} \to \iota$. -/
@[simps] def equivUnary (ι : Type*) : CodeSpace ι 1 ≃ (ℕ → ι) where
  toFun ω r := CodeLayer.equivUnary ι r (ω.layer r)
  invFun w := ⟨fun r ↦ (CodeLayer.equivUnary ι r).symm (w r)⟩
  left_inv ω := ext fun r ↦ (CodeLayer.equivUnary ι r).symm_apply_apply (ω.layer r)
  right_inv w := funext fun r ↦ (CodeLayer.equivUnary ι r).apply_symm_apply (w r)

end CodeSpace

/-- Extension of `α : CodePrefix ι m k` to an infinite code in `CodeSpace ι m` by filling all
layers at depths `r ≥ k` with the constant layer assigning `a : ι`. -/
def CodePrefix.extendConst (α : CodePrefix ι m k) (a : ι) : CodeSpace ι m :=
  ⟨fun r ↦ if hr : r < k then α.layer ⟨r, hr⟩ else CodeLayer.const m r a⟩

lemma CodePrefix.extendConst_def (α : CodePrefix ι m k) (a : ι) :
    α.extendConst a =
      ⟨fun r ↦ if hr : r < k then α.layer ⟨r, hr⟩ else CodeLayer.const m r a⟩ := rfl

@[simp, grind =] lemma CodePrefix.extendConst_layer_of_lt (α : CodePrefix ι m k) (a : ι) {r : ℕ}
    (hr : r < k) : (α.extendConst a).layer r = α.layer ⟨r, hr⟩ := by simp [extendConst, hr]

@[simp, grind =] lemma CodePrefix.extendConst_layer_of_ge (α : CodePrefix ι m k) (a : ι) {r : ℕ}
    (hr : k ≤ r) : (α.extendConst a).layer r = CodeLayer.const m r a := by
  simp [extendConst, not_lt.mpr hr]

@[simp, grind =] lemma CodeSpace.prefixOf_extendConst (α : CodePrefix ι m k) (a : ι) :
    (α.extendConst a).prefixOf k = α := by apply CodePrefix.ext; intro r; simp

/-- Extending prefixes by a fixed symbol `a : ι` is a right inverse to prefix truncation. -/
lemma CodeSpace.rightInverse_extendConst (a : ι) (k : ℕ) :
    Function.RightInverse (fun α : CodePrefix ι m k ↦ α.extendConst a)
      (fun ω : CodeSpace ι m ↦ ω.prefixOf k) :=
  fun α ↦ prefixOf_extendConst α a

/-- Prefix truncation `ω ↦ ω.prefixOf k` from `CodeSpace ι m` to `CodePrefix ι m k` is surjective
whenever the alphabet `ι` is nonempty. -/
theorem CodeSpace.prefixOf_surjective [Nonempty ι] (k : ℕ) :
    Function.Surjective (fun ω : CodeSpace ι m ↦ ω.prefixOf k) := by
  obtain ⟨a⟩ := ‹Nonempty ι›
  exact (rightInverse_extendConst (m := m) a k).surjective

end InfiniteCodeSpace

section IteratedProducts

/-- Big-endian base-$m$ radix equivalence $(\mathrm{Fin}\,k \to \mathrm{Fin}\,m) \simeq
\mathrm{Fin}(m^k)$, sending $(\epsilon_0, \dots, \epsilon_{k-1})$ to
$\sum_{i < k} \epsilon_i m^{k - 1 - i}$. -/
def pathRadixEquiv (m k : ℕ) : (Fin k → Fin m) ≃ Fin (m ^ k) :=
  (Equiv.arrowCongr Fin.revPerm (Equiv.refl (Fin m))).trans finFunctionFinEquiv

lemma pathRadixEquiv_def (m k : ℕ) :
    pathRadixEquiv m k =
      (Equiv.arrowCongr Fin.revPerm (Equiv.refl (Fin m))).trans finFunctionFinEquiv := rfl

/-- Explicit big-endian base-$m$ sum formula for `pathRadixEquiv`. -/
@[simp, grind =] theorem pathRadixEquiv_apply_val (m k : ℕ) (ε : Fin k → Fin m) :
    (pathRadixEquiv m k ε : ℕ) = ∑ i : Fin k, (ε i : ℕ) * m ^ (k - 1 - (i : ℕ)) := by
  simp only [pathRadixEquiv, Equiv.trans_apply, finFunctionFinEquiv_apply, Equiv.arrowCongr_apply,
    Function.comp_apply, Equiv.refl_apply, Fin.revPerm_symm]
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
  congr 2
  omega

/-- Explicit floor-modulo digit extraction formula for `(pathRadixEquiv m k).symm`. -/
@[simp, grind =] theorem pathRadixEquiv_symm_apply_val (m k : ℕ) (p : Fin (m ^ k)) (i : Fin k) :
    ((pathRadixEquiv m k).symm p i : ℕ) = (p : ℕ) / m ^ (k - 1 - (i : ℕ)) % m := by
  simp only [pathRadixEquiv, Equiv.symm_trans_apply, Equiv.arrowCongr_symm, Fin.revPerm_symm,
    Equiv.refl_symm, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.refl_apply,
    Fin.revPerm_apply, finFunctionFinEquiv_symm_apply_val, Fin.val_rev]
  have hexp : k - ((i : ℕ) + 1) = k - 1 - (i : ℕ) := by omega
  rw [hexp]

/-- Recursive big-endian radix step
$P_{m,k+1}(\epsilon \widehat{\;} j) = m\,P_{m,k}(\epsilon) + j$. -/
theorem pathRadixEquiv_snoc_val (m k : ℕ) (ε : Fin k → Fin m) (j : Fin m) :
    (pathRadixEquiv m (k + 1) (Fin.snoc ε j) : ℕ) =
      m * (pathRadixEquiv m k ε : ℕ) + (j : ℕ) := by
  rw [pathRadixEquiv_apply_val, Fin.sum_univ_castSucc, Fin.snoc_last, Fin.val_last,
    Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, pathRadixEquiv_apply_val, Finset.mul_sum]
  refine congr_arg (· + (j : ℕ)) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Fin.snoc_castSucc, Fin.val_castSucc]
  have hexp : k - (i : ℕ) = (k - 1 - (i : ℕ)) + 1 := by omega
  rw [hexp, pow_succ', Nat.mul_left_comm]

/-- Recursive $m$-ary product space $X_k$, equal to $X$ at depth $0$ and
$\mathrm{Fin}\,m \to X_k$ at depth $k + 1$. -/
def IteratedProduct (m : ℕ) (X : Type*) : ℕ → Type _
  | 0 => X
  | k + 1 => Fin m → IteratedProduct m X k

namespace IteratedProduct

lemma zero_def (m : ℕ) (X : Type*) : IteratedProduct m X 0 = X := rfl

lemma succ_def (m : ℕ) (X : Type*) (k : ℕ) :
    IteratedProduct m X (k + 1) = (Fin m → IteratedProduct m X k) := rfl

/-- Canonical uncurrying bijection $\Phi_{m,X,k} : X_k \simeq ((\mathrm{Fin}\,k \to
\mathrm{Fin}\,m) \to X)$. -/
def equivFun (m : ℕ) (X : Type*) : ∀ k : ℕ, IteratedProduct m X k ≃ ((Fin k → Fin m) → X)
  | 0 =>
    { toFun := fun x _ ↦ x
      invFun := fun f ↦ f Fin.elim0
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun _ ↦ congr_arg f (Subsingleton.elim _ _) }
  | k + 1 =>
    { toFun := fun x ε ↦ equivFun m X k (x (ε 0)) (Fin.tail ε)
      invFun := fun f i ↦ (equivFun m X k).symm (fun ε ↦ f (Fin.cons i ε))
      left_inv := fun x ↦ funext fun i ↦ by simp
      right_inv := fun f ↦ funext fun ε ↦ by simp }

lemma equivFun_zero_def (m : ℕ) {X : Type*} (x : IteratedProduct m X 0) :
    equivFun m X 0 x = fun _ ↦ x := rfl

lemma equivFun_succ_def (m : ℕ) {X : Type*} (k : ℕ) (x : IteratedProduct m X (k + 1)) :
    equivFun m X (k + 1) x = fun ε ↦ equivFun m X k (x (ε 0)) (Fin.tail ε) := rfl

@[simp, grind =] lemma equivFun_zero_apply (m : ℕ) {X : Type*} (x : IteratedProduct m X 0)
    (ε : Fin 0 → Fin m) : equivFun m X 0 x ε = x := rfl

@[simp, grind =] lemma equivFun_zero_symm_apply (m : ℕ) {X : Type*} (f : (Fin 0 → Fin m) → X) :
    (equivFun m X 0).symm f = f Fin.elim0 := rfl

@[simp, grind =] lemma equivFun_succ_apply (m : ℕ) {X : Type*} (k : ℕ)
    (x : IteratedProduct m X (k + 1)) (ε : Fin (k + 1) → Fin m) :
    equivFun m X (k + 1) x ε = equivFun m X k (x (ε 0)) (Fin.tail ε) := rfl

@[simp, grind =] lemma equivFun_succ_symm_apply (m : ℕ) {X : Type*} (k : ℕ)
    (f : (Fin (k + 1) → Fin m) → X) (i : Fin m) :
    (equivFun m X (k + 1)).symm f i = (equivFun m X k).symm (fun ε ↦ f (Fin.cons i ε)) := rfl

lemma equivFun_succ_cons (m : ℕ) {X : Type*} (k : ℕ) (x : IteratedProduct m X (k + 1))
    (i : Fin m) (ε : Fin k → Fin m) :
    equivFun m X (k + 1) x (Fin.cons i ε) = equivFun m X k (x i) ε := by simp

/-- `Nonempty` instance on `IteratedProduct m X k` induced by `[Nonempty X]`. -/
instance instNonempty (m : ℕ) (X : Type*) [Nonempty X] (k : ℕ) :
    Nonempty (IteratedProduct m X k) :=
  Nonempty.map (equivFun m X k).symm inferInstance

/-- Recursive supremum `PseudoMetricSpace` structure on `IteratedProduct m X k`. -/
noncomputable instance instPseudoMetricSpace (m : ℕ) (X : Type*) [PseudoMetricSpace X] (k : ℕ) :
    PseudoMetricSpace (IteratedProduct m X k) :=
  Nat.rec (motive := fun k ↦ PseudoMetricSpace (IteratedProduct m X k))
    ‹PseudoMetricSpace X›
    (fun k ih ↦ @pseudoMetricSpacePi (Fin m) (fun _ ↦ IteratedProduct m X k) _ (fun _ ↦ ih)) k

lemma edist_equivFun (m : ℕ) {X : Type*} [PseudoMetricSpace X] (k : ℕ)
    (x y : IteratedProduct m X k) :
    edist (equivFun m X k x) (equivFun m X k y) = edist x y := by
  induction k with
  | zero =>
    rw [edist_pi_def, Finset.univ_unique, Finset.sup_singleton]; rfl
  | succ k ih =>
    have hstep : edist x y = ⨆ i : Fin m, edist (x i) (y i) := by
      rw [← Finset.sup_univ_eq_iSup]; rfl
    rw [hstep, edist_pi_def, Finset.sup_univ_eq_iSup]
    simp_rw [← ih, edist_pi_def, Finset.sup_univ_eq_iSup]
    refine le_antisymm (iSup_le fun ε ↦ ?_) (iSup_le fun i ↦ iSup_le fun δ ↦ ?_)
    · exact le_iSup₂_of_le (ε 0) (Fin.tail ε) le_rfl
    · rw [← equivFun_succ_cons m k x i δ, ← equivFun_succ_cons m k y i δ]
      exact le_iSup (fun ε : Fin (k + 1) → Fin m ↦
        edist (equivFun m X (k + 1) x ε) (equivFun m X (k + 1) y ε)) (Fin.cons i δ)

/-- Canonical isometric equivalence $\Phi_{m,X,k} : X_k \simeq_{\mathrm{iso}}
((\mathrm{Fin}\,k \to \mathrm{Fin}\,m) \to X)$ for the supremum pseudometrics. -/
noncomputable def isometryEquivFun (m : ℕ) (X : Type*) [PseudoMetricSpace X] (k : ℕ) :
    IteratedProduct m X k ≃ᵢ ((Fin k → Fin m) → X) where
  toEquiv := equivFun m X k
  isometry_toFun x y := edist_equivFun m k x y

lemma isometryEquivFun_def (m : ℕ) (X : Type*) [PseudoMetricSpace X] (k : ℕ) :
    isometryEquivFun m X k =
      { toEquiv := equivFun m X k, isometry_toFun := fun x y ↦ edist_equivFun m k x y } := rfl

@[simp, grind =] lemma isometryEquivFun_apply (m : ℕ) {X : Type*} [PseudoMetricSpace X] (k : ℕ)
    (x : IteratedProduct m X k) : isometryEquivFun m X k x = equivFun m X k x := rfl

@[simp, grind =] lemma isometryEquivFun_symm_apply (m : ℕ) {X : Type*} [PseudoMetricSpace X]
    (k : ℕ) (f : (Fin k → Fin m) → X) :
    (isometryEquivFun m X k).symm f = (equivFun m X k).symm f := rfl

/-- Recursive supremum `MetricSpace` structure on `IteratedProduct m X k`. -/
noncomputable instance instMetricSpace (m : ℕ) (X : Type*) [MetricSpace X] (k : ℕ) :
    MetricSpace (IteratedProduct m X k) where
  toPseudoMetricSpace := instPseudoMetricSpace m X k
  eq_of_dist_eq_zero {x y} h :=
    (isometryEquivFun m X k).injective
      (eq_of_dist_eq_zero (((isometryEquivFun m X k).dist_eq x y).trans h))

/-- `CompleteSpace` instance on `IteratedProduct m X k` induced by `[CompleteSpace X]`. -/
instance instCompleteSpace (m : ℕ) (X : Type*) [PseudoMetricSpace X] [CompleteSpace X] (k : ℕ) :
    CompleteSpace (IteratedProduct m X k) :=
  (isometryEquivFun m X k).completeSpace

/-- Flattening isometric equivalence $((\mathrm{Fin}\,k \to \mathrm{Fin}\,m) \to X)
\simeq_{\mathrm{iso}} (\mathrm{Fin}(m^k) \to X)$ induced by `pathRadixEquiv`. -/
noncomputable def pathIsometryEquivFlat (m : ℕ) (X : Type*) [PseudoMetricSpace X] (k : ℕ) :
    ((Fin k → Fin m) → X) ≃ᵢ (Fin (m ^ k) → X) :=
  IsometryEquiv.piCongrLeft (Y := fun _ ↦ X) (pathRadixEquiv m k)

lemma pathIsometryEquivFlat_def (m : ℕ) (X : Type*) [PseudoMetricSpace X] (k : ℕ) :
    pathIsometryEquivFlat m X k =
      IsometryEquiv.piCongrLeft (Y := fun _ ↦ X) (pathRadixEquiv m k) := rfl

@[simp, grind =] lemma pathIsometryEquivFlat_apply (m : ℕ) {X : Type*} [PseudoMetricSpace X]
    (k : ℕ) (f : (Fin k → Fin m) → X) (p : Fin (m ^ k)) :
    pathIsometryEquivFlat m X k f p = f ((pathRadixEquiv m k).symm p) := by
  simp [pathIsometryEquivFlat]

@[simp, grind =] lemma pathIsometryEquivFlat_symm_apply (m : ℕ) {X : Type*} [PseudoMetricSpace X]
    (k : ℕ) (g : Fin (m ^ k) → X) (ε : Fin k → Fin m) :
    (pathIsometryEquivFlat m X k).symm g ε = g (pathRadixEquiv m k ε) := by
  simp [pathIsometryEquivFlat]

/-- Flattening isometric equivalence $X_k \simeq_{\mathrm{iso}} (\mathrm{Fin}(m^k) \to X)$ in
big-endian base-$m$ path order. -/
noncomputable def isometryEquivFlat (m : ℕ) (X : Type*) [PseudoMetricSpace X] (k : ℕ) :
    IteratedProduct m X k ≃ᵢ (Fin (m ^ k) → X) :=
  (isometryEquivFun m X k).trans (pathIsometryEquivFlat m X k)

lemma isometryEquivFlat_def (m : ℕ) (X : Type*) [PseudoMetricSpace X] (k : ℕ) :
    isometryEquivFlat m X k = (isometryEquivFun m X k).trans (pathIsometryEquivFlat m X k) := rfl

@[simp, grind =] lemma isometryEquivFlat_apply (m : ℕ) {X : Type*} [PseudoMetricSpace X] (k : ℕ)
    (x : IteratedProduct m X k) (p : Fin (m ^ k)) :
    isometryEquivFlat m X k x p = equivFun m X k x ((pathRadixEquiv m k).symm p) := by
  simp [isometryEquivFlat]

@[simp, grind =] lemma isometryEquivFlat_symm_apply (m : ℕ) {X : Type*} [PseudoMetricSpace X]
    (k : ℕ) (g : Fin (m ^ k) → X) :
    (isometryEquivFlat m X k).symm g =
      (equivFun m X k).symm (fun ε ↦ g (pathRadixEquiv m k ε)) := by
  simp only [isometryEquivFlat, IsometryEquiv.symm_trans_apply, isometryEquivFun_symm_apply]
  exact congr_arg (equivFun m X k).symm (funext fun ε ↦ pathIsometryEquivFlat_symm_apply m k g ε)

end IteratedProduct

/-- Isometric equivalence $((\mathrm{Fin}\,k \to \mathrm{Fin}\,1) \to X) \simeq_{\mathrm{iso}} X$
in the classical unary case $m = 1$. -/
noncomputable def unaryPathIsometryEquiv (X : Type*) [PseudoMetricSpace X] (k : ℕ) :
    ((Fin k → Fin 1) → X) ≃ᵢ X :=
  IsometryEquiv.funUnique (Fin k → Fin 1) X

lemma unaryPathIsometryEquiv_def (X : Type*) [PseudoMetricSpace X] (k : ℕ) :
    unaryPathIsometryEquiv X k = IsometryEquiv.funUnique (Fin k → Fin 1) X := rfl

@[simp, grind =] lemma unaryPathIsometryEquiv_apply {X : Type*} [PseudoMetricSpace X] (k : ℕ)
    (x : (Fin k → Fin 1) → X) : unaryPathIsometryEquiv X k x = x (fun _ ↦ 0) := rfl

@[simp, grind =] lemma unaryPathIsometryEquiv_symm_apply {X : Type*} [PseudoMetricSpace X] (k : ℕ)
    (x : X) (ε : Fin k → Fin 1) : (unaryPathIsometryEquiv X k).symm x ε = x := rfl

end IteratedProducts

end Dynamics
