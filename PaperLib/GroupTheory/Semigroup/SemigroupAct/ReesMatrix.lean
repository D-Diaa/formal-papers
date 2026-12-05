module

public import PaperLib.GroupTheory.Semigroup.ReesMatrix
public import PaperLib.GroupTheory.Semigroup.SemigroupAct.Basic

/-!
# Rees Matrix Semigroups: Idempotents, Factorizability, and Functoriality

Additional API for the canonical Rees matrix semigroup `Semigroup.ReesMatrix`
($\mathcal{M}(S, U, V, p)$, defined in `PaperLib.GroupTheory.Semigroup.ReesMatrix`):
emptiness/nonemptiness/nontriviality criteria, idempotent classification via inner inverses,
factorizability criteria (both empty and nonempty index-set regimes), functorial homomorphisms and
multiplicative equivalences with variable index sets, and concrete `[Nontrivial]` separation
witnesses.

## Main definitions

- `PaperLib.Semigroup.ReesMatrix.map`, `PaperLib.Semigroup.ReesMatrix.mulEquiv`: functorial
  multiplicative homomorphisms and equivalences under sandwich compatibility with variable index
  sets.

## Main results

- `PaperLib.Semigroup.isEmpty_reesMatrix_iff`, `PaperLib.Semigroup.nonempty_reesMatrix_iff`,
  `PaperLib.Semigroup.nontrivial_reesMatrix_iff`: emptiness, nonemptiness, and nontriviality
  criteria.
- `PaperLib.Semigroup.isIdempotentElem_reesMatrix_iff`,
  `PaperLib.Semigroup.ReesMatrix.isIdempotentElem_iff'`,
  `PaperLib.Semigroup.ReesMatrix.isIdempotentElem_mk_one`,
  `PaperLib.Semigroup.isIdempotentElem_reesMatrix_iff_isInnerInverse`:
  idempotent classification $s\, p(v, u)\, s = s$.
- `PaperLib.Semigroup.isFactorizable_reesMatrix_iff`,
  `PaperLib.Semigroup.ReesMatrix.isFactorizable_coeff_of_isFactorizable`,
  `PaperLib.Semigroup.ReesMatrix.isFactorizable_of_mem_sandwich_left_id`,
  `PaperLib.Semigroup.ReesMatrix.isFactorizable_of_mem_sandwich_right_id`,
  `PaperLib.Semigroup.ReesMatrix.isFactorizable_of_monoid_one_mem_range`,
  `PaperLib.Semigroup.ReesMatrix.isFactorizable_of_isEmpty`: factorizability characterizations for
  nonempty and empty index sets.
- `PaperLib.Semigroup.ReesMatrix.map_id`, `PaperLib.Semigroup.ReesMatrix.map_comp`,
  `PaperLib.Semigroup.ReesMatrix.map_injective`, `PaperLib.Semigroup.ReesMatrix.map_surjective`,
  `PaperLib.Semigroup.ReesMatrix.mulEquiv_refl`, `PaperLib.Semigroup.ReesMatrix.mulEquiv_symm`,
  `PaperLib.Semigroup.ReesMatrix.mulEquiv_trans`: functoriality and isomorphism properties.
- `PaperLib.Semigroup.exists_nontrivial_reesMatrix_factorizable_separation`: concrete `[Nontrivial]`
  witness separating factorizable and non-factorizable Rees matrix semigroups.

## References

- D. Rees, *On semi-groups*, Math. Proc. Cambridge Philos. Soc. (1940),
  `doi:10.1017/s0305004100017436`.
- A. H. Clifford and G. B. Preston, *The Algebraic Theory of Semigroups, Volume I*, Mathematical
  Surveys **7**, American Mathematical Society, 1961, `doi:10.1090/surv/007.1`.
- M. V. Lawson, *Rees matrix semigroups*, Proc. Edinburgh Math. Soc. (1990),
  `doi:10.1017/s0013091500028856`.
- J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press, 1995,
  ISBN `0-19-851194-9`, `doi:10.1093/oso/9780198511946.001.0001`.
- S. Talwar, *Strong Morita equivalence and a generalisation of the Rees theorem*,
  J. Algebra (1996), `doi:10.1006/jabr.1996.0125`.
- H. Ayık and N. Ruškuc, *Generators and relations of Rees matrix semigroups*,
  Proc. Edinburgh Math. Soc. (1999), `doi:10.1017/s0013091500020472`.

## Tags

Rees matrix semigroup, idempotent, inner inverse, factorizable semigroup, semigroup homomorphism
-/

public section

namespace PaperLib

open _root_.Semigroup

namespace Semigroup

/-! ### 1. Size Predicates -/

/-- `ReesMatrix S U V p` is empty iff at least one of $S$, $U$, or $V$ is empty. -/
theorem isEmpty_reesMatrix_iff (S U V : Type*) (p : V → U → S) :
    IsEmpty (_root_.Semigroup.ReesMatrix S U V p) ↔ IsEmpty S ∨ IsEmpty U ∨ IsEmpty V := by
  rw [(_root_.Semigroup.ReesMatrix.equivProd S U V p).isEmpty_congr]
  simp only [isEmpty_prod]
  tauto

/-- `ReesMatrix S U V p` is nonempty iff all three types $S$, $U$, and $V$ are nonempty. -/
theorem nonempty_reesMatrix_iff (S U V : Type*) (p : V → U → S) :
    Nonempty (_root_.Semigroup.ReesMatrix S U V p) ↔ Nonempty S ∧ Nonempty U ∧ Nonempty V := by
  rw [← not_isEmpty_iff, isEmpty_reesMatrix_iff]
  simp only [not_or, not_isEmpty_iff]

/-- `ReesMatrix S U V p` is nontrivial iff all three types are nonempty and at least one of $S$,
$U$, or $V$ is nontrivial. -/
theorem nontrivial_reesMatrix_iff (S U V : Type*) (p : V → U → S) :
    Nontrivial (_root_.Semigroup.ReesMatrix S U V p) ↔
      Nonempty S ∧ Nonempty U ∧ Nonempty V ∧ (Nontrivial S ∨ Nontrivial U ∨ Nontrivial V) := by
  constructor
  · rintro ⟨⟨x, y, hxy⟩⟩
    refine ⟨⟨x.val⟩, ⟨x.row⟩, ⟨x.col⟩, ?_⟩
    by_contra h
    simp only [not_or, not_nontrivial_iff_subsingleton] at h
    rcases h with ⟨hS, hU, hV⟩
    exact hxy (_root_.Semigroup.ReesMatrix.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
      (Subsingleton.elim _ _))
  · rintro ⟨⟨s⟩, ⟨u⟩, ⟨v⟩, h | h | h⟩
    · obtain ⟨s₁, s₂, hs⟩ := exists_pair_ne S
      exact ⟨⟨⟨u, s₁, v⟩, ⟨u, s₂, v⟩, fun e ↦ hs (congrArg _root_.Semigroup.ReesMatrix.val e)⟩⟩
    · obtain ⟨u₁, u₂, hu⟩ := exists_pair_ne U
      exact ⟨⟨⟨u₁, s, v⟩, ⟨u₂, s, v⟩, fun e ↦ hu (congrArg _root_.Semigroup.ReesMatrix.row e)⟩⟩
    · obtain ⟨v₁, v₂, hv⟩ := exists_pair_ne V
      exact ⟨⟨⟨u, s, v₁⟩, ⟨u, s, v₂⟩, fun e ↦ hv (congrArg _root_.Semigroup.ReesMatrix.col e)⟩⟩

/-! ### 2. Idempotents -/

namespace ReesMatrix

/-- Characterization of idempotent elements $x \in \mathcal{M}(S, U, V, p)$:
$x^2 = x \iff x_{\mathrm{val}}\, p(x_{\mathrm{col}}, x_{\mathrm{row}})\, x_{\mathrm{val}} =
x_{\mathrm{val}}$. -/
theorem isIdempotentElem_iff' {S U V : Type*} [Semigroup S] {p : V → U → S}
    {x : _root_.Semigroup.ReesMatrix S U V p} :
    IsIdempotentElem x ↔ x.val * p x.col x.row * x.val = x.val := by
  rw [_root_.isIdempotentElem_iff, _root_.Semigroup.ReesMatrix.ext_iff,
    _root_.Semigroup.ReesMatrix.mul_row, _root_.Semigroup.ReesMatrix.mul_val,
    _root_.Semigroup.ReesMatrix.mul_col]
  simp only [true_and, and_true]

/-- Over a monoid $M$, every entry $(u, 1_M, v)$ with $p(v, u) = 1_M$ is idempotent in
$\mathcal{M}(M, U, V, p)$. -/
theorem isIdempotentElem_mk_one {M U V : Type*} [Monoid M] {p : V → U → M}
    {u : U} {v : V} (hp : p v u = 1) :
    IsIdempotentElem (⟨u, 1, v⟩ : _root_.Semigroup.ReesMatrix M U V p) :=
  isIdempotentElem_iff'.mpr (by simp only [hp, mul_one])

end ReesMatrix

/-- An element $(u, s, v) \in \mathcal{M}(S, U, V, p)$ is idempotent if and only if
$s\, p(v, u)\, s = s$. -/
@[simp, grind =] theorem isIdempotentElem_reesMatrix_iff {S U V : Type*} [Semigroup S]
    {p : V → U → S} {u : U} {s : S} {v : V} :
    IsIdempotentElem (⟨u, s, v⟩ : _root_.Semigroup.ReesMatrix S U V p) ↔ s * p v u * s = s :=
  ReesMatrix.isIdempotentElem_iff'

/-- An element $(u, s, v) \in \mathcal{M}(S, U, V, p)$ is idempotent if and only if $s$ is an
inner inverse of $p(v, u)$ in $S$. -/
theorem isIdempotentElem_reesMatrix_iff_isInnerInverse {S U V : Type*} [Semigroup S]
    {p : V → U → S} {u : U} {s : S} {v : V} :
    IsIdempotentElem (⟨u, s, v⟩ : _root_.Semigroup.ReesMatrix S U V p) ↔
      IsInnerInverse s (p v u) := by
  rw [isIdempotentElem_reesMatrix_iff, isInnerInverse_iff]

/-! ### 3. Factorizability of Rees Matrix Semigroups -/

/-- When $U$ and $V$ are nonempty, $\mathcal{M}(S, U, V, p)$ is factorizable if and only if
$S = S\,\mathrm{im}(p)\,S$. -/
theorem isFactorizable_reesMatrix_iff {S U V : Type*} [Semigroup S] {p : V → U → S}
    [Nonempty U] [Nonempty V] :
    IsFactorizable (_root_.Semigroup.ReesMatrix S U V p) ↔
      ∀ s : S, ∃ s₁ s₂ : S, ∃ v : V, ∃ u : U, s₁ * p v u * s₂ = s := by
  rw [isFactorizable_iff]
  constructor
  · intro h s
    obtain ⟨u₀⟩ := ‹Nonempty U›; obtain ⟨v₀⟩ := ‹Nonempty V›
    obtain ⟨x₁, x₂, hx⟩ := h ⟨u₀, s, v₀⟩
    refine ⟨x₁.val, x₂.val, x₁.col, x₂.row, ?_⟩
    simpa only [_root_.Semigroup.ReesMatrix.mul_val] using
      (congrArg _root_.Semigroup.ReesMatrix.val hx).symm
  · intro h ⟨u, s, v⟩
    obtain ⟨s₁, s₂, v₀, u₀, hs⟩ := h s
    exact ⟨⟨u, s₁, v₀⟩, ⟨u₀, s₂, v⟩, by rw [_root_.Semigroup.ReesMatrix.mk_mul_mk, hs]⟩

namespace ReesMatrix

/-- Factorizability of $\mathcal{M}(S, U, V, p)$ with nonempty index sets forces the coefficient
semigroup $S$ to be factorizable. -/
theorem isFactorizable_coeff_of_isFactorizable {S U V : Type*} [Semigroup S] {p : V → U → S}
    [Nonempty U] [Nonempty V] (h : IsFactorizable (_root_.Semigroup.ReesMatrix S U V p)) :
    IsFactorizable S := by
  rw [isFactorizable_iff]
  intro s
  obtain ⟨s₁, s₂, v, u, hs⟩ := isFactorizable_reesMatrix_iff.mp h s
  exact ⟨s₁ * p v u, s₂, hs.symm⟩

/-- If the sandwich image $\mathrm{im}(p)$ contains a left identity $e$ of $S$, then
$\mathcal{M}(S, U, V, p)$ is factorizable. -/
theorem isFactorizable_of_mem_sandwich_left_id {S U V : Type*} [Semigroup S] {p : V → U → S}
    {e : S} (he : e ∈ Set.range (Function.uncurry p)) (hid : ∀ x : S, e * x = x) :
    IsFactorizable (_root_.Semigroup.ReesMatrix S U V p) := by
  obtain ⟨⟨v₀, u₀⟩, hp⟩ := he
  change p v₀ u₀ = e at hp
  have hU : Nonempty U := ⟨u₀⟩; have hV : Nonempty V := ⟨v₀⟩
  rw [isFactorizable_reesMatrix_iff]
  exact fun s ↦ ⟨e, s, v₀, u₀, by rw [hp, hid e, hid s]⟩

/-- If the sandwich image $\mathrm{im}(p)$ contains a right identity $e$ of $S$, then
$\mathcal{M}(S, U, V, p)$ is factorizable. -/
theorem isFactorizable_of_mem_sandwich_right_id {S U V : Type*} [Semigroup S] {p : V → U → S}
    {e : S} (he : e ∈ Set.range (Function.uncurry p)) (hid : ∀ x : S, x * e = x) :
    IsFactorizable (_root_.Semigroup.ReesMatrix S U V p) := by
  obtain ⟨⟨v₀, u₀⟩, hp⟩ := he
  change p v₀ u₀ = e at hp
  have hU : Nonempty U := ⟨u₀⟩; have hV : Nonempty V := ⟨v₀⟩
  rw [isFactorizable_reesMatrix_iff]
  exact fun s ↦ ⟨s, e, v₀, u₀, by rw [hp, hid s, hid s]⟩

/-- Over a monoid $M$, if $1_M \in \mathrm{im}(p)$, then $\mathcal{M}(M, U, V, p)$ is
factorizable. -/
theorem isFactorizable_of_monoid_one_mem_range {M U V : Type*} [Monoid M] {p : V → U → M}
    (h1 : (1 : M) ∈ Set.range (Function.uncurry p)) :
    IsFactorizable (_root_.Semigroup.ReesMatrix M U V p) :=
  isFactorizable_of_mem_sandwich_left_id h1 one_mul

/-- If any of $S$, $U$, or $V$ is empty, then $\mathcal{M}(S, U, V, p)$ is empty and hence
vacuously factorizable. -/
theorem isFactorizable_of_isEmpty {S U V : Type*} [Semigroup S] {p : V → U → S}
    (h : IsEmpty S ∨ IsEmpty U ∨ IsEmpty V) :
    IsFactorizable (_root_.Semigroup.ReesMatrix S U V p) := by
  have hE : IsEmpty (_root_.Semigroup.ReesMatrix S U V p) :=
    (isEmpty_reesMatrix_iff S U V p).mpr h
  rw [isFactorizable_iff]
  exact fun x ↦ hE.elim x

/-! ### 4. Functoriality and Multiplicative Equivalences -/

/-- Functorial multiplicative homomorphism $\mathcal{M}(S, U, V, p) \to_{\mathrm{n}*}
\mathcal{M}(T, U', V', q)$ induced by $f : S \to_{\mathrm{n}*} T$ and index maps
$g_U : U \to U'$, $g_V : V \to V'$ satisfying $f(p(v, u)) = q(g_V(v), g_U(u))$. -/
@[expose] def map {S T U U' V V' : Type*} [Semigroup S] [Semigroup T] {p : V → U → S}
    {q : V' → U' → T} (f : S →ₙ* T) (gU : U → U') (gV : V → V')
    (hpq : ∀ v u, f (p v u) = q (gV v) (gU u)) :
    _root_.Semigroup.ReesMatrix S U V p →ₙ* _root_.Semigroup.ReesMatrix T U' V' q where
  toFun x := ⟨gU x.row, f x.val, gV x.col⟩
  map_mul' x y := by
    ext <;> simp only [_root_.Semigroup.ReesMatrix.mul_row, _root_.Semigroup.ReesMatrix.mul_val,
      _root_.Semigroup.ReesMatrix.mul_col, map_mul, hpq]

@[simp, grind =] theorem map_apply {S T U U' V V' : Type*} [Semigroup S] [Semigroup T]
    {p : V → U → S} {q : V' → U' → T} (f : S →ₙ* T) (gU : U → U') (gV : V → V')
    (hpq : ∀ v u, f (p v u) = q (gV v) (gU u)) (x : _root_.Semigroup.ReesMatrix S U V p) :
    map f gU gV hpq x = ⟨gU x.row, f x.val, gV x.col⟩ := rfl

@[simp] theorem map_id {S U V : Type*} [Semigroup S] {p : V → U → S} :
    map (MulHom.id S) (id : U → U) (id : V → V) (fun _ _ ↦ rfl) =
      MulHom.id (_root_.Semigroup.ReesMatrix S U V p) := rfl

/-- Composition law for `ReesMatrix.map`. -/
theorem map_comp {S T R U U' U'' V V' V'' : Type*} [Semigroup S] [Semigroup T] [Semigroup R]
    {p : V → U → S} {q : V' → U' → T} {r : V'' → U'' → R}
    (f₂ : T →ₙ* R) (f₁ : S →ₙ* T) (gU₂ : U' → U'') (gU₁ : U → U')
    (gV₂ : V' → V'') (gV₁ : V → V')
    (h₂ : ∀ v u, f₂ (q v u) = r (gV₂ v) (gU₂ u))
    (h₁ : ∀ v u, f₁ (p v u) = q (gV₁ v) (gU₁ u)) :
    (map f₂ gU₂ gV₂ h₂).comp (map f₁ gU₁ gV₁ h₁) =
      map (f₂.comp f₁) (gU₂ ∘ gU₁) (gV₂ ∘ gV₁)
        (fun v u ↦ by simp only [MulHom.comp_apply, Function.comp_apply, h₁, h₂]) := rfl

/-- `ReesMatrix.map` is injective whenever its coefficient and index maps are injective. -/
theorem map_injective {S T U U' V V' : Type*} [Semigroup S] [Semigroup T]
    {p : V → U → S} {q : V' → U' → T}
    {f : S →ₙ* T} {gU : U → U'} {gV : V → V'} (hpq : ∀ v u, f (p v u) = q (gV v) (gU u))
    (hf : Function.Injective f) (hU : Function.Injective gU) (hV : Function.Injective gV) :
    Function.Injective (map f gU gV hpq) := by
  intro x y hxy
  rw [_root_.Semigroup.ReesMatrix.ext_iff] at hxy ⊢
  exact ⟨hU hxy.1, hf hxy.2.1, hV hxy.2.2⟩

/-- `ReesMatrix.map` is surjective whenever its coefficient and index maps are surjective. -/
theorem map_surjective {S T U U' V V' : Type*} [Semigroup S] [Semigroup T]
    {p : V → U → S} {q : V' → U' → T}
    {f : S →ₙ* T} {gU : U → U'} {gV : V → V'} (hpq : ∀ v u, f (p v u) = q (gV v) (gU u))
    (hf : Function.Surjective f) (hU : Function.Surjective gU) (hV : Function.Surjective gV) :
    Function.Surjective (map f gU gV hpq) := by
  intro y
  obtain ⟨u, hu⟩ := hU y.row; obtain ⟨s, hs⟩ := hf y.val; obtain ⟨v, hv⟩ := hV y.col
  exact ⟨⟨u, s, v⟩, by ext <;> simp only [map_apply, hu, hs, hv]⟩

/-- Multiplicative equivalence $\mathcal{M}(S, U, V, p) \simeq^* \mathcal{M}(T, U', V', q)$
induced by $f : S \simeq^* T$ and index bijections $e_U : U \simeq U'$, $e_V : V \simeq V'$
satisfying $f(p(v, u)) = q(e_V(v), e_U(u))$. -/
@[expose] def mulEquiv {S T U U' V V' : Type*} [Semigroup S] [Semigroup T] {p : V → U → S}
    {q : V' → U' → T} (f : S ≃* T) (eU : U ≃ U') (eV : V ≃ V')
    (hpq : ∀ v u, f (p v u) = q (eV v) (eU u)) :
    _root_.Semigroup.ReesMatrix S U V p ≃* _root_.Semigroup.ReesMatrix T U' V' q where
  toFun x := ⟨eU x.row, f x.val, eV x.col⟩
  invFun y := ⟨eU.symm y.row, f.symm y.val, eV.symm y.col⟩
  left_inv x := by
    ext <;> simp only [_root_.Equiv.symm_apply_apply, _root_.MulEquiv.symm_apply_apply]
  right_inv y := by
    ext <;> simp only [_root_.Equiv.apply_symm_apply, _root_.MulEquiv.apply_symm_apply]
  map_mul' x y := by
    ext <;> simp only [_root_.Semigroup.ReesMatrix.mul_row, _root_.Semigroup.ReesMatrix.mul_val,
      _root_.Semigroup.ReesMatrix.mul_col, map_mul, hpq]

@[simp, grind =] theorem mulEquiv_apply {S T U U' V V' : Type*} [Semigroup S] [Semigroup T]
    {p : V → U → S} {q : V' → U' → T} (f : S ≃* T) (eU : U ≃ U') (eV : V ≃ V')
    (hpq : ∀ v u, f (p v u) = q (eV v) (eU u)) (x : _root_.Semigroup.ReesMatrix S U V p) :
    mulEquiv f eU eV hpq x = ⟨eU x.row, f x.val, eV x.col⟩ := rfl

@[simp, grind =] theorem mulEquiv_symm_apply {S T U U' V V' : Type*} [Semigroup S] [Semigroup T]
    {p : V → U → S} {q : V' → U' → T} (f : S ≃* T) (eU : U ≃ U') (eV : V ≃ V')
    (hpq : ∀ v u, f (p v u) = q (eV v) (eU u)) (y : _root_.Semigroup.ReesMatrix T U' V' q) :
    (mulEquiv f eU eV hpq).symm y = ⟨eU.symm y.row, f.symm y.val, eV.symm y.col⟩ := rfl

@[simp] theorem mulEquiv_refl {S U V : Type*} [Semigroup S] {p : V → U → S} :
    mulEquiv (_root_.MulEquiv.refl S) (_root_.Equiv.refl U) (_root_.Equiv.refl V)
      (fun _ _ ↦ rfl) = _root_.MulEquiv.refl (_root_.Semigroup.ReesMatrix S U V p) := rfl

/-- Underlying `MulHom` of `ReesMatrix.mulEquiv` equals `ReesMatrix.map`. -/
theorem mulEquiv_toMulHom {S T U U' V V' : Type*} [Semigroup S] [Semigroup T]
    {p : V → U → S} {q : V' → U' → T} (f : S ≃* T) (eU : U ≃ U') (eV : V ≃ V')
    (hpq : ∀ v u, f (p v u) = q (eV v) (eU u)) :
    (mulEquiv f eU eV hpq).toMulHom = map f.toMulHom eU eV hpq := rfl

/-- Symmetry of `ReesMatrix.mulEquiv`. -/
theorem mulEquiv_symm {S T U U' V V' : Type*} [Semigroup S] [Semigroup T]
    {p : V → U → S} {q : V' → U' → T} (f : S ≃* T) (eU : U ≃ U') (eV : V ≃ V')
    (hpq : ∀ v u, f (p v u) = q (eV v) (eU u)) :
    (mulEquiv f eU eV hpq).symm =
      mulEquiv f.symm eU.symm eV.symm (fun v' u' ↦ by
        apply f.injective
        simp only [_root_.MulEquiv.apply_symm_apply, hpq, _root_.Equiv.apply_symm_apply]) := rfl

/-- Transitivity of `ReesMatrix.mulEquiv`. -/
theorem mulEquiv_trans {S T R U U' U'' V V' V'' : Type*} [Semigroup S] [Semigroup T] [Semigroup R]
    {p : V → U → S} {q : V' → U' → T} {r : V'' → U'' → R}
    (f₁ : S ≃* T) (f₂ : T ≃* R) (eU₁ : U ≃ U') (eU₂ : U' ≃ U'')
    (eV₁ : V ≃ V') (eV₂ : V' ≃ V'')
    (h₁ : ∀ v u, f₁ (p v u) = q (eV₁ v) (eU₁ u))
    (h₂ : ∀ v u, f₂ (q v u) = r (eV₂ v) (eU₂ u)) :
    (mulEquiv f₁ eU₁ eV₁ h₁).trans (mulEquiv f₂ eU₂ eV₂ h₂) =
      mulEquiv (f₁.trans f₂) (eU₁.trans eU₂) (eV₁.trans eV₂) (fun v u ↦ by
        simp only [_root_.MulEquiv.trans_apply, _root_.Equiv.trans_apply, h₁, h₂]) := rfl

end ReesMatrix

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section NontrivialWitnesses

namespace ReesMatrix

/-- Positive `[Nontrivial]` witness: $\mathcal{M}(\mathbb{Z}/2\mathbb{Z}, \mathrm{Bool},
\mathrm{Bool}, \delta)$ is finite, nontrivial, factorizable (since $1 \in \mathrm{im}(p)$), and
contains distinct nonzero-valued idempotents as well as a non-idempotent element. -/
private theorem nontrivial_factorizable_witness_zmod2_bool :
    let p : Bool → Bool → ZMod 2 := fun v u ↦ if v = u then 1 else 0
    Nontrivial (_root_.Semigroup.ReesMatrix (ZMod 2) Bool Bool p) ∧
      Finite (_root_.Semigroup.ReesMatrix (ZMod 2) Bool Bool p) ∧
      IsFactorizable (_root_.Semigroup.ReesMatrix (ZMod 2) Bool Bool p) ∧
      IsIdempotentElem (⟨false, 1, false⟩ : _root_.Semigroup.ReesMatrix (ZMod 2) Bool Bool p) ∧
      IsIdempotentElem (⟨true, 1, true⟩ : _root_.Semigroup.ReesMatrix (ZMod 2) Bool Bool p) ∧
      (⟨false, 1, false⟩ : _root_.Semigroup.ReesMatrix (ZMod 2) Bool Bool p) ≠ ⟨true, 1, true⟩ ∧
      ¬ IsIdempotentElem (⟨false, 1, true⟩ : _root_.Semigroup.ReesMatrix (ZMod 2) Bool Bool p) := by
  intro p
  refine ⟨inferInstance, inferInstance,
    isFactorizable_of_monoid_one_mem_range ⟨(false, false), by simp [p]⟩,
    isIdempotentElem_mk_one (by simp [p]),
    isIdempotentElem_mk_one (by simp [p]), ?_, ?_⟩
  · decide
  · simp [p]

/-- Negative `[Nontrivial]` witness: over the factorizable monoid $\mathbb{Z}/2\mathbb{Z}$, the
zero sandwich map $p \equiv 0$ produces a nontrivial Rees matrix semigroup that is not
factorizable, while still possessing idempotent and non-idempotent elements. -/
private theorem nontrivial_not_isFactorizable_witness_zmod2_bool :
    let p : Bool → Bool → ZMod 2 := fun _ _ ↦ 0
    Nontrivial (_root_.Semigroup.ReesMatrix (ZMod 2) Bool Bool p) ∧
      IsFactorizable (ZMod 2) ∧
      ¬ IsFactorizable (_root_.Semigroup.ReesMatrix (ZMod 2) Bool Bool p) ∧
      IsIdempotentElem (⟨false, 0, false⟩ : _root_.Semigroup.ReesMatrix (ZMod 2) Bool Bool p) ∧
      ¬ IsIdempotentElem
        (⟨false, 1, false⟩ : _root_.Semigroup.ReesMatrix (ZMod 2) Bool Bool p) := by
  intro p
  refine ⟨inferInstance, Monoid.hasLocalUnits (ZMod 2) |>.hasWeakLocalUnits.isFactorizable,
    fun hF ↦ ?_, by simp [p], by simp [p]⟩
  obtain ⟨s₁, s₂, _, _, hs⟩ := isFactorizable_reesMatrix_iff.mp hF (1 : ZMod 2)
  revert hs
  simp [p]

/-- Empty-index boundary witness: `ReesMatrix (ZMod 2) Empty Bool` is empty and vacuously
factorizable. -/
private theorem empty_index_factorizable_witness_zmod2 :
    let p : Bool → Empty → ZMod 2 := fun _ ↦ Empty.elim
    IsEmpty (_root_.Semigroup.ReesMatrix (ZMod 2) Empty Bool p) ∧
      IsFactorizable (_root_.Semigroup.ReesMatrix (ZMod 2) Empty Bool p) := by
  intro p
  exact ⟨(isEmpty_reesMatrix_iff (ZMod 2) Empty Bool p).mpr (Or.inr (Or.inl inferInstance)),
    isFactorizable_of_isEmpty (Or.inr (Or.inl inferInstance))⟩

end ReesMatrix

/-- Existential separation witness: over the same coefficient monoid $\mathbb{Z}/2\mathbb{Z}$ and
index sets `Bool`, `Bool`, sandwich maps separate factorizable from non-factorizable nontrivial
Rees matrix semigroups. -/
theorem exists_nontrivial_reesMatrix_factorizable_separation :
    ∃ (p₁ p₂ : Bool → Bool → ZMod 2),
      Nontrivial (_root_.Semigroup.ReesMatrix (ZMod 2) Bool Bool p₁) ∧
      IsFactorizable (_root_.Semigroup.ReesMatrix (ZMod 2) Bool Bool p₁) ∧
      Nontrivial (_root_.Semigroup.ReesMatrix (ZMod 2) Bool Bool p₂) ∧
      ¬ IsFactorizable (_root_.Semigroup.ReesMatrix (ZMod 2) Bool Bool p₂) :=
  ⟨fun v u ↦ if v = u then 1 else 0, fun _ _ ↦ 0,
    ReesMatrix.nontrivial_factorizable_witness_zmod2_bool.1,
    ReesMatrix.nontrivial_factorizable_witness_zmod2_bool.2.2.1,
    ReesMatrix.nontrivial_not_isFactorizable_witness_zmod2_bool.1,
    ReesMatrix.nontrivial_not_isFactorizable_witness_zmod2_bool.2.2.1⟩

end NontrivialWitnesses

end Semigroup

end PaperLib
