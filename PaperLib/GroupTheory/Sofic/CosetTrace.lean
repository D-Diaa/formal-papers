module

public import PaperLib.RepresentationTheory.PositiveDefinite.InvariantCharacter
public import TauCeti.GroupTheory.Perm.WreathProduct.Monomial

/-!
# Normalized Coset Transversals, Wreath Induction, and Fixed-Point Group Traces

This module develops normalized left-coset transversals $t : G / N \to G$ with $t(1 N) = 1$,
transversal 1-cocycles $c_t(g, q) = t(g \cdot q)^{-1} g t(q) \in N$, wreath-induced coset
permutations $\mathrm{Ind}_t(\sigma_0)(g) \in \mathrm{Perm}((G / N) \times X)$ and homomorphisms,
compatibility bridges to `Subgroup.LeftTransversal`, `TauCeti.lWord`, and `TauCeti.WreathProduct`,
normalized fixed-point group traces $\chi_X(g) = |\mathrm{Fix}_X(g)| / |X|$
(`Group.IsPositiveType` and `Group.IsGroupTrace`), transitive coset traces $\chi_{G / H}$, orbit
decompositions over $X / G$, and coinduced subgroup traces $\mathrm{Ind}_{N, t}^G(\varphi)$. All
results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.Subgroup.IsNormalizedCosetTransversal`,
  `PaperLib.Subgroup.normalizedCosetTransversal`,
  `PaperLib.Subgroup.exists_isNormalizedCosetTransversal`: normalized left-coset sections
  $t : G / N \to G$ and existence.
* `PaperLib.Subgroup.cosetTransversalCocycle`, `PaperLib.Subgroup.cosetTransversalCocycle_one`,
  `PaperLib.Subgroup.cosetTransversalCocycle_mul`: the transversal 1-cocycle
  $c_t(g, q) = t(g \cdot q)^{-1} g t(q) \in N$ for any left-coset section $t$.
* `PaperLib.Subgroup.inducedCosetPerm`, `PaperLib.Subgroup.inducedCosetPermHom`:
  wreath-induced coset permutations and homomorphisms.
* `PaperLib.Subgroup.IsNormalizedCosetTransversal.toLeftTransversal`,
  `PaperLib.Subgroup.leftTransversalRep_toLeftTransversal`,
  `PaperLib.Subgroup.coe_cosetTransversalCocycle_eq_lWord`,
  `PaperLib.Subgroup.inducedCosetPermHom_apply_eq_monomialHom_smul`,
  `PaperLib.Subgroup.inducedCosetPermHom_eq_imprimitiveToPerm_comp`: compatibility bridges to
  `Subgroup.LeftTransversal`, `TauCeti.lWord`, `TauCeti.WreathProduct`, and `Subgroup.monomialHom`.
* `PaperLib.MulAction.fixedPointTrace`, `PaperLib.MulAction.isPositiveType_fixedPointTrace`,
  `PaperLib.MulAction.isGroupTrace_fixedPointTrace`: normalized fixed-point traces and positive
  definiteness.
* `PaperLib.Subgroup.cosetFixedTrace`, `PaperLib.MulAction.fixedPointTrace_eq_sum_orbits`:
  transitive coset fixed-point traces $\chi_{G / H}$ and orbit decomposition over $X / G$.
* `PaperLib.Subgroup.coinducedTrace`, `PaperLib.Subgroup.coinducedTrace_eq_sum_div`,
  `PaperLib.Subgroup.coinducedTrace_one`, `PaperLib.Subgroup.coinducedTrace_const_one`:
  coinduced subgroup traces $\mathrm{Ind}_{N, t}^G(\varphi) : G \to \mathbb{C}$.

## References

* Gábor Elek and Endre Szabó (2006), *On sofic groups*, Journal of Group Theory **9**, 161–171,
  doi:10.1515/jgt.2006.011.
* Vladimir G. Pestov (2008), *Hyperlinear and Sofic Groups: A Brief Guide*, Bulletin of Symbolic
  Logic **14** (2008), no. 4, 449–480, doi:10.2178/bsl/1231081461.
* Tullio Ceccherini-Silberstein and Michel Coornaert (2010), *Cellular Automata and Groups*,
  Springer Monographs in Mathematics, Springer, ISBN 978-3-642-14033-4,
  doi:10.1007/978-3-642-14034-1.
* Valerio Capraro and Martino Lupini (2015), *Introduction to Sofic and Hyperlinear Groups and
  Connes' Embedding Conjecture*, Lecture Notes in Mathematics **2136**, Springer,
  ISBN 978-3-319-19332-8, doi:10.1007/978-3-319-19333-5.
* Oren Becker, Alexander Lubotzky, and Andreas Thom (2019), *Stability and invariant random
  subgroups*, Duke Mathematical Journal **168** (2019), no. 12, 2207–2234,
  doi:10.1215/00127094-2019-0024.
-/

public section

namespace PaperLib.Subgroup

open _root_.Subgroup

/-! ### Normalized left-coset transversals -/

section NormalizedCosetTransversal

variable {G : Type*} [Group G]

/-- A map $t : G / N \to G$ is a *normalized left-coset transversal* for $N \le G$ if
$(t(q) : G / N) = q$ for every $q \in G / N$ and $t(1 N) = 1$. -/
@[expose]
def IsNormalizedCosetTransversal (N : Subgroup G) (t : G ⧸ N → G) : Prop :=
  (∀ q : G ⧸ N, (t q : G ⧸ N) = q) ∧ t ((1 : G) : G ⧸ N) = 1

/-- Logical characterization of `PaperLib.Subgroup.IsNormalizedCosetTransversal`. -/
theorem isNormalizedCosetTransversal_iff (N : Subgroup G) (t : G ⧸ N → G) :
    IsNormalizedCosetTransversal N t ↔
      (∀ q : G ⧸ N, (t q : G ⧸ N) = q) ∧ t ((1 : G) : G ⧸ N) = 1 := Iff.rfl

namespace IsNormalizedCosetTransversal

variable {N : Subgroup G} {t : G ⧸ N → G}

/-- Section property $(t(q) : G / N) = q$ of a normalized left-coset transversal. -/
lemma coe_eq (ht : IsNormalizedCosetTransversal N t) (q : G ⧸ N) : (t q : G ⧸ N) = q := ht.1 q

/-- Identity normalization $t(1 N) = 1$ of a normalized left-coset transversal. -/
lemma map_one (ht : IsNormalizedCosetTransversal N t) : t ((1 : G) : G ⧸ N) = 1 := ht.2

/-- Under a normalized left-coset transversal $t : G / N \to G$, an element $g \in G$ fixes
$q \in G / N$ if and only if $t(q)^{-1} g t(q) \in N$. -/
theorem smul_eq_self_iff (ht : IsNormalizedCosetTransversal N t) (g : G) (q : G ⧸ N) :
    g • q = q ↔ (t q)⁻¹ * g * t q ∈ N := by
  have hsmul : g • (t q : G ⧸ N) = ((g * t q : G) : G ⧸ N) := rfl
  conv_lhs => rw [← ht.coe_eq q]
  rw [hsmul, eq_comm, QuotientGroup.eq, mul_assoc]

end IsNormalizedCosetTransversal

/-- Canonical normalized left-coset transversal $t : G / N \to G$ sending $1 N$ to $1$ and every
other coset $q \in G / N$ to `Quotient.out q`. -/
noncomputable def normalizedCosetTransversal (N : Subgroup G) (q : G ⧸ N) : G := by
  classical exact if q = ((1 : G) : G ⧸ N) then 1 else q.out

/-- Explicit formula for `PaperLib.Subgroup.normalizedCosetTransversal` under a `Decidable`
instance. -/
lemma normalizedCosetTransversal_def (N : Subgroup G) (q : G ⧸ N)
    [Decidable (q = ((1 : G) : G ⧸ N))] :
    normalizedCosetTransversal N q = if q = ((1 : G) : G ⧸ N) then 1 else q.out := by
  dsimp only [normalizedCosetTransversal]
  by_cases hq : q = ((1 : G) : G ⧸ N) <;> simp [hq]

/-- `PaperLib.Subgroup.normalizedCosetTransversal` sends the identity coset $1 N$ to $1$. -/
@[simp, grind =]
theorem normalizedCosetTransversal_one (N : Subgroup G) :
    normalizedCosetTransversal N ((1 : G) : G ⧸ N) = 1 := by
  classical simp [normalizedCosetTransversal_def]

/-- Every representative chosen by `PaperLib.Subgroup.normalizedCosetTransversal` projects back
to $q$. -/
@[simp, grind =]
theorem coe_normalizedCosetTransversal (N : Subgroup G) (q : G ⧸ N) :
    ((normalizedCosetTransversal N q : G) : G ⧸ N) = q := by
  classical
  rw [normalizedCosetTransversal_def]
  split_ifs with hq
  · exact hq.symm
  · exact QuotientGroup.out_eq' q

/-- Every subgroup $N \le G$ has `normalizedCosetTransversal N` as a normalized transversal. -/
theorem isNormalizedCosetTransversal_normalizedCosetTransversal (N : Subgroup G) :
    IsNormalizedCosetTransversal N (normalizedCosetTransversal N) :=
  ⟨coe_normalizedCosetTransversal N, normalizedCosetTransversal_one N⟩

/-- Every subgroup $N \le G$ admits a normalized left-coset transversal. -/
theorem exists_isNormalizedCosetTransversal (N : Subgroup G) :
    ∃ t : G ⧸ N → G, IsNormalizedCosetTransversal N t :=
  ⟨normalizedCosetTransversal N, isNormalizedCosetTransversal_normalizedCosetTransversal N⟩

end NormalizedCosetTransversal

/-! ### Transversal 1-cocycles -/

section CosetTransversalCocycle

variable {G : Type*} [Group G] {N : Subgroup G} {t : G ⧸ N → G}

/-- For any left-coset section $t : G / N \to G$, $g \in G$, and $q \in G / N$, the element
$t(g \cdot q)^{-1} g t(q)$ belongs to $N$. -/
theorem cosetTransversalCocycle_mem (ht : ∀ q : G ⧸ N, (t q : G ⧸ N) = q) (g : G) (q : G ⧸ N) :
    (t (g • q))⁻¹ * g * t q ∈ N := by
  rw [mul_assoc, ← QuotientGroup.eq]
  calc
    (t (g • q) : G ⧸ N) = g • q := ht (g • q)
    _ = g • (t q : G ⧸ N) := by rw [ht q]
    _ = ((g * t q : G) : G ⧸ N) := rfl

/-- The transversal 1-cocycle $c_t : G \times (G / N) \to N$ associated to a left-coset section
$t : G / N \to G$, defined by $c_t(g, q) = t(g \cdot q)^{-1} g t(q) \in N$. -/
def cosetTransversalCocycle (ht : ∀ q : G ⧸ N, (t q : G ⧸ N) = q) (g : G) (q : G ⧸ N) : N :=
  ⟨(t (g • q))⁻¹ * g * t q, cosetTransversalCocycle_mem ht g q⟩

/-- Coercion of `PaperLib.Subgroup.cosetTransversalCocycle` to the ambient group $G$. -/
@[simp, grind =]
lemma coe_cosetTransversalCocycle (ht : ∀ q : G ⧸ N, (t q : G ⧸ N) = q) (g : G) (q : G ⧸ N) :
    (cosetTransversalCocycle ht g q : G) = (t (g • q))⁻¹ * g * t q := by
  dsimp only [cosetTransversalCocycle]

/-- Identity law $c_t(1, q) = 1$ for `PaperLib.Subgroup.cosetTransversalCocycle`. -/
@[simp, grind =]
theorem cosetTransversalCocycle_one (ht : ∀ q : G ⧸ N, (t q : G ⧸ N) = q) (q : G ⧸ N) :
    cosetTransversalCocycle ht 1 q = 1 := by ext; simp

/-- Multiplicative 1-cocycle law $c_t(g_1 g_2, q) = c_t(g_1, g_2 \cdot q)\, c_t(g_2, q)$. -/
@[simp, grind =]
theorem cosetTransversalCocycle_mul (ht : ∀ q : G ⧸ N, (t q : G ⧸ N) = q) (g₁ g₂ : G)
    (q : G ⧸ N) :
    cosetTransversalCocycle ht (g₁ * g₂) q =
      cosetTransversalCocycle ht g₁ (g₂ • q) * cosetTransversalCocycle ht g₂ q := by
  ext; simp [mul_smul, mul_assoc]

/-- Whenever $g \cdot q = q$, `PaperLib.Subgroup.cosetTransversalCocycle ht g q` coerces to
$t(q)^{-1} g t(q)$. -/
theorem coe_cosetTransversalCocycle_of_smul_eq_self (ht : ∀ q : G ⧸ N, (t q : G ⧸ N) = q)
    {g : G} {q : G ⧸ N} (hq : g • q = q) :
    (cosetTransversalCocycle ht g q : G) = (t q)⁻¹ * g * t q := by
  rw [coe_cosetTransversalCocycle, hq]

/-- At the identity coset $1 N$, a subgroup element $n \in N$ satisfies $c_t(n, 1 N) = n$ for any
normalized left-coset transversal $t$. -/
theorem cosetTransversalCocycle_one_coset_of_mem (ht : IsNormalizedCosetTransversal N t)
    {n : G} (hn : n ∈ N) :
    cosetTransversalCocycle ht.coe_eq n ((1 : G) : G ⧸ N) = ⟨n, hn⟩ := by
  ext
  have hsmul : n • ((1 : G) : G ⧸ N) = ((1 : G) : G ⧸ N) := by
    change ((n * 1 : G) : G ⧸ N) = ((1 : G) : G ⧸ N)
    rw [mul_one, QuotientGroup.eq, mul_one, inv_mem_iff]
    exact hn
  rw [coe_cosetTransversalCocycle, hsmul, ht.map_one, inv_one, one_mul, mul_one]

end CosetTransversalCocycle

/-! ### Wreath-induced coset permutations -/

section InducedCosetPerm

variable {G X : Type*} [Group G] {N : Subgroup G} {t : G ⧸ N → G}

/-- Wreath-induced permutation $\mathrm{Ind}_t(\sigma_0)(g) \in \mathrm{Perm}((G / N) \times X)$ of
$\sigma_0 : N \to \mathrm{Perm}(X)$ along a left-coset section $t$, acting by
$(q, x) \mapsto (g \cdot q, \sigma_0(c_t(g, q))(x))$. -/
def inducedCosetPerm (ht : ∀ q : G ⧸ N, (t q : G ⧸ N) = q) (σ₀ : N → Equiv.Perm X) (g : G) :
    Equiv.Perm ((G ⧸ N) × X) where
  toFun p := (g • p.1, σ₀ (cosetTransversalCocycle ht g p.1) p.2)
  invFun p := (g⁻¹ • p.1, (σ₀ (cosetTransversalCocycle ht g (g⁻¹ • p.1)))⁻¹ p.2)
  left_inv := fun ⟨q, x⟩ ↦ by simp
  right_inv := fun ⟨q, x⟩ ↦ by simp

/-- Pointwise evaluation of `PaperLib.Subgroup.inducedCosetPerm` on $(q, x) \in (G / N) \times X$.
-/
@[simp, grind =]
lemma inducedCosetPerm_apply (ht : ∀ q : G ⧸ N, (t q : G ⧸ N) = q) (σ₀ : N → Equiv.Perm X)
    (g : G) (q : G ⧸ N) (x : X) :
    inducedCosetPerm ht σ₀ g (q, x) = (g • q, σ₀ (cosetTransversalCocycle ht g q) x) := by
  dsimp only [inducedCosetPerm]; rfl

/-- Inverse evaluation of `PaperLib.Subgroup.inducedCosetPerm` on $(q, x) \in (G / N) \times X$.
-/
@[simp, grind =]
lemma inducedCosetPerm_symm_apply (ht : ∀ q : G ⧸ N, (t q : G ⧸ N) = q)
    (σ₀ : N → Equiv.Perm X) (g : G) (q : G ⧸ N) (x : X) :
    (inducedCosetPerm ht σ₀ g).symm (q, x) =
      (g⁻¹ • q, (σ₀ (cosetTransversalCocycle ht g (g⁻¹ • q)))⁻¹ x) := by
  dsimp only [inducedCosetPerm]; rfl

/-- If $\sigma_0(1) = 1$, then `PaperLib.Subgroup.inducedCosetPerm ht σ₀ 1 = 1`. -/
theorem inducedCosetPerm_one (ht : ∀ q : G ⧸ N, (t q : G ⧸ N) = q) {σ₀ : N → Equiv.Perm X}
    (h1 : σ₀ 1 = 1) :
    inducedCosetPerm ht σ₀ 1 = 1 := by
  ext ⟨q, x⟩ <;> simp [h1]

/-- For a homomorphism $\rho_0 : N \to* \mathrm{Perm}(X)$, `PaperLib.Subgroup.inducedCosetPerm`
preserves multiplication. -/
@[simp, grind =]
theorem inducedCosetPerm_mul (ht : ∀ q : G ⧸ N, (t q : G ⧸ N) = q) (ρ₀ : N →* Equiv.Perm X)
    (g₁ g₂ : G) :
    inducedCosetPerm ht ρ₀ (g₁ * g₂) =
      inducedCosetPerm ht ρ₀ g₁ * inducedCosetPerm ht ρ₀ g₂ := by
  ext ⟨q, x⟩ <;> simp [mul_smul]

/-- Wreath-induced permutation homomorphism
$\mathrm{Ind}_t(\rho_0) : G \to* \mathrm{Perm}((G / N) \times X)$ associated to
$\rho_0 : N \to* \mathrm{Perm}(X)$ and a left-coset section $t$. -/
@[expose]
def inducedCosetPermHom (ht : ∀ q : G ⧸ N, (t q : G ⧸ N) = q) (ρ₀ : N →* Equiv.Perm X) :
    G →* Equiv.Perm ((G ⧸ N) × X) where
  toFun := inducedCosetPerm ht ρ₀
  map_one' := inducedCosetPerm_one ht ρ₀.map_one
  map_mul' := inducedCosetPerm_mul ht ρ₀

/-- Evaluation of `PaperLib.Subgroup.inducedCosetPermHom` at $g \in G$. -/
@[simp, grind =]
lemma inducedCosetPermHom_apply (ht : ∀ q : G ⧸ N, (t q : G ⧸ N) = q) (ρ₀ : N →* Equiv.Perm X)
    (g : G) :
    inducedCosetPermHom ht ρ₀ g = inducedCosetPerm ht ρ₀ g := rfl

end InducedCosetPerm

/-! ### Compatibility bridges to `TauCeti.TransversalWord` and `TauCeti.WreathProduct` -/

section TauCetiBridge

variable {G : Type*} [Group G] {N : Subgroup G} {t : G ⧸ N → G}

namespace IsNormalizedCosetTransversal

/-- The bundled left transversal `N.LeftTransversal` with range `Set.range t` associated to `ht`.
-/
def toLeftTransversal (ht : IsNormalizedCosetTransversal N t) : N.LeftTransversal :=
  ⟨Set.range t, Subgroup.isComplement_range_left ht.coe_eq⟩

/-- Underlying carrier set of
`PaperLib.Subgroup.IsNormalizedCosetTransversal.toLeftTransversal`. -/
@[simp, grind =]
lemma coe_toLeftTransversal (ht : IsNormalizedCosetTransversal N t) :
    (ht.toLeftTransversal : Set G) = Set.range t := by
  dsimp only [toLeftTransversal]

end IsNormalizedCosetTransversal

/-- Extracting representatives via `Subgroup.leftTransversalRep` from `ht.toLeftTransversal`
recovers $t$. -/
@[simp, grind =]
theorem leftTransversalRep_toLeftTransversal (ht : IsNormalizedCosetTransversal N t) :
    N.leftTransversalRep ht.toLeftTransversal = t :=
  Subgroup.leftTransversalRep_range N t ht.coe_eq

/-- Compatibility bridge identifying `(cosetTransversalCocycle ht g q : G)` with
`TauCeti.lWord N t (g • q) g`. -/
theorem coe_cosetTransversalCocycle_eq_lWord (ht : ∀ q : G ⧸ N, (t q : G ⧸ N) = q) (g : G)
    (q : G ⧸ N) :
    (cosetTransversalCocycle ht g q : G) = TauCeti.lWord N t (g • q) g := by
  rw [coe_cosetTransversalCocycle, TauCeti.lWord_def, inv_smul_smul]

/-- Coordinate of `N.monomialHom ht.toLeftTransversal g` at $g \cdot q$ equals
`PaperLib.Subgroup.cosetTransversalCocycle ht.coe_eq g q`. -/
theorem monomialHom_toLeftTransversal_left_smul (ht : IsNormalizedCosetTransversal N t) (g : G)
    (q : G ⧸ N) :
    (N.monomialHom ht.toLeftTransversal g).left (g • q) =
      cosetTransversalCocycle ht.coe_eq g q :=
  Subtype.ext (by simp [TauCeti.lWord_def])

/-- Compatibility bridge identifying the action of `PaperLib.Subgroup.inducedCosetPermHom` on
$(q, x)$ with the imprimitive action of `TauCeti.WreathProduct.map ρ₀` composed with
`Subgroup.monomialHom`. -/
theorem inducedCosetPermHom_apply_eq_monomialHom_smul {X : Type*}
    (ht : IsNormalizedCosetTransversal N t) (ρ₀ : N →* Equiv.Perm X) (g : G) (q : G ⧸ N)
    (x : X) :
    inducedCosetPermHom ht.coe_eq ρ₀ g (q, x) =
      (TauCeti.WreathProduct.map ρ₀ (N.monomialHom ht.toLeftTransversal g)) • (q, x) := by
  rw [TauCeti.WreathProduct.imprimitive_smul, TauCeti.WreathProduct.map_right,
    TauCeti.WreathProduct.map_left, monomialHom_right,
    monomialHom_toLeftTransversal_left_smul ht g q]
  rfl

/-- Compatibility bridge factoring `PaperLib.Subgroup.inducedCosetPermHom` through
`Subgroup.monomialHom`, `TauCeti.WreathProduct.map`, and
`TauCeti.WreathProduct.imprimitiveToPerm`. -/
theorem inducedCosetPermHom_eq_imprimitiveToPerm_comp {X : Type*}
    (ht : IsNormalizedCosetTransversal N t) (ρ₀ : N →* Equiv.Perm X) :
    inducedCosetPermHom ht.coe_eq ρ₀ =
      (TauCeti.WreathProduct.imprimitiveToPerm (Equiv.Perm X) (G ⧸ N) X).comp
        ((TauCeti.WreathProduct.map ρ₀).comp (N.monomialHom ht.toLeftTransversal)) := by
  apply MonoidHom.ext
  intro g
  apply Equiv.ext
  rintro ⟨q, x⟩
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, TauCeti.WreathProduct.imprimitiveToPerm_apply,
    ← TauCeti.WreathProduct.imprimitive_smul]
  exact inducedCosetPermHom_apply_eq_monomialHom_smul ht ρ₀ g q x

end TauCetiBridge

end PaperLib.Subgroup

/-! ### Normalized fixed-point traces on group actions -/

namespace PaperLib.MulAction

open _root_.MulAction

section FixedPointTrace

variable (G X : Type*) [Group G] [MulAction G X]

/-- Normalized fixed-point trace $\chi_X : G \to \mathbb{C}$ of a $G$-set $X$, defined by
$\chi_X(g) = |\mathrm{Fix}_X(g)| / |X|$ via `Nat.card` ($0$ when $X$ is empty or infinite). -/
noncomputable def fixedPointTrace (g : G) : ℂ :=
  ((Nat.card (MulAction.fixedBy X g) : ℂ) / (Nat.card X : ℂ))

/-- Pointwise evaluation of `PaperLib.MulAction.fixedPointTrace`. -/
lemma fixedPointTrace_apply (g : G) :
    fixedPointTrace G X g = ((Nat.card (MulAction.fixedBy X g) : ℂ) / (Nat.card X : ℂ)) := by
  dsimp only [fixedPointTrace]

/-- On an empty $G$-set $X$, `PaperLib.MulAction.fixedPointTrace G X` evaluates identically
to $0$. -/
theorem fixedPointTrace_of_isEmpty [IsEmpty X] (g : G) : fixedPointTrace G X g = 0 := by
  rw [fixedPointTrace_apply, Nat.card_eq_zero.mpr (Or.inl ‹IsEmpty X›), Nat.cast_zero, div_zero]

/-- On an infinite $G$-set $X$, `PaperLib.MulAction.fixedPointTrace G X` evaluates identically
to $0$. -/
theorem fixedPointTrace_of_infinite [Infinite X] (g : G) : fixedPointTrace G X g = 0 := by
  rw [fixedPointTrace_apply, Nat.card_eq_zero_of_infinite (α := X), Nat.cast_zero, div_zero]

/-- On any nonempty finite $G$-set $X$, `PaperLib.MulAction.fixedPointTrace G X 1 = 1`. -/
theorem fixedPointTrace_one [Finite X] [Nonempty X] : fixedPointTrace G X 1 = 1 := by
  have hne : (Nat.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.card_pos (α := X)).ne'
  have hfix : (MulAction.fixedBy X (1 : G) : Set X) = Set.univ := by ext x; simp
  rw [fixedPointTrace_apply, hfix, Nat.card_coe_set_eq, Set.ncard_univ, div_self hne]

/-- Trace commutativity $\chi_X(a b) = \chi_X(b a)$ of `PaperLib.MulAction.fixedPointTrace` on
any $G$-set $X$. -/
theorem fixedPointTrace_mul_comm (a b : G) :
    fixedPointTrace G X (a * b) = fixedPointTrace G X (b * a) := by
  have hcard : Nat.card (MulAction.fixedBy X (a * b)) =
      Nat.card (MulAction.fixedBy X (b * a)) :=
    Nat.card_congr
      { toFun := fun ⟨x, hx⟩ ↦ ⟨b • x, by
          rw [MulAction.mem_fixedBy] at hx ⊢
          rw [mul_smul, smul_smul a b x, hx]⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨b⁻¹ • y, by
          rw [MulAction.mem_fixedBy] at hy ⊢
          rw [mul_smul, smul_inv_smul, ← inv_smul_eq_iff, inv_inv, ← mul_smul, hy]⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (inv_smul_smul b x)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (smul_inv_smul b y) }
  simp [fixedPointTrace_apply, hcard]

end FixedPointTrace

section FixedPointTraceFintype

variable (G X : Type*) [Group G] [MulAction G X] [Fintype X] [DecidableEq X]

/-- Explicit `Finset.filter` ratio formula for `PaperLib.MulAction.fixedPointTrace` on a
`Fintype` $G$-set $X$ with decidable equality. -/
theorem fixedPointTrace_eq_filter_div_of_fintype (g : G) :
    fixedPointTrace G X g =
      (((Finset.univ.filter fun x : X ↦ g • x = x).card : ℂ) / (Fintype.card X : ℂ)) := by
  have hcard : Nat.card (MulAction.fixedBy X g) =
      (Finset.univ.filter fun x : X ↦ g • x = x).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_ofFinset _ fun x ↦ by simp [MulAction.mem_fixedBy]
  rw [fixedPointTrace_apply, hcard, Nat.card_eq_fintype_card]

end FixedPointTraceFintype

section FixedPointTraceCongr

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]

/-- $G$-equivariant bijections preserve `PaperLib.MulAction.fixedPointTrace`. -/
theorem fixedPointTrace_congr_equiv (e : X ≃ Y) (he : ∀ (g : G) (x : X), e (g • x) = g • e x)
    (g : G) :
    fixedPointTrace G X g = fixedPointTrace G Y g := by
  have hcardFix : Nat.card (MulAction.fixedBy X g) = Nat.card (MulAction.fixedBy Y g) :=
    Nat.card_congr
      { toFun := fun ⟨x, hx⟩ ↦ ⟨e x, by rw [MulAction.mem_fixedBy, ← he g x, hx]⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, by
          rw [MulAction.mem_fixedBy]
          exact e.injective (by rw [he g (e.symm y), e.apply_symm_apply, hy])⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y) }
  rw [fixedPointTrace_apply, fixedPointTrace_apply, Nat.card_congr e, hcardFix]

end FixedPointTraceCongr

section FixedPointTracePositiveType

variable (G X : Type*) [Group G] [MulAction G X] [Finite X]

/-- For every finite $G$-set $X$, `PaperLib.MulAction.fixedPointTrace G X` is of positive type
on $G$. -/
theorem isPositiveType_fixedPointTrace : Group.IsPositiveType (fixedPointTrace G X) := by
  classical
  cases nonempty_fintype X
  rcases isEmpty_or_nonempty X with hEmpty | hNe
  · have hzero : fixedPointTrace G X = 0 := funext (fixedPointTrace_of_isEmpty G X)
    rw [hzero]
    exact Group.IsPositiveType.zero
  · rw [Group.isPositiveType_iff]
    intro m g c
    have hpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsum_eq :
        (∑ i : Fin m, ∑ j : Fin m,
            c i * star (c j) * fixedPointTrace G X ((g j)⁻¹ * g i)) =
          ((∑ x : X, ∑ y : X,
            (Complex.normSq (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g i • x = y), c i) : ℂ)) /
              (Fintype.card X : ℂ)) := by
      simp_rw [fixedPointTrace_eq_filter_div_of_fintype G X, ← mul_div_assoc, ← Finset.sum_div]
      congr 1
      have hterm (i j : Fin m) :
          c i * star (c j) *
              ((Finset.univ.filter fun x : X ↦ ((g j)⁻¹ * g i) • x = x).card : ℂ) =
            ∑ x : X, if g i • x = g j • x then c i * star (c j) else 0 := by
        have hfilt : (Finset.univ.filter fun x : X ↦ ((g j)⁻¹ * g i) • x = x) =
            Finset.univ.filter fun x : X ↦ g i • x = g j • x := by
          ext x; simp [mul_smul, inv_smul_eq_iff]
        rw [hfilt, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx_eq : g i • x = g j • x <;> simp [hx_eq]
      simp_rw [hterm]
      have hx_id (x : X) :
          (∑ i : Fin m, ∑ j : Fin m, if g i • x = g j • x then c i * star (c j) else 0) =
            ∑ y : X, (Complex.normSq
              (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g i • x = y), c i) : ℂ) := by
        have hy_expand (y : X) :
            (Complex.normSq (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g i • x = y), c i) : ℂ) =
              ∑ i : Fin m, ∑ j : Fin m,
                if g i • x = y ∧ g j • x = y then c i * star (c j) else 0 := by
          rw [← Complex.mul_conj, ← Complex.star_def, star_sum, Finset.sum_mul]
          simp_rw [Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : g i • x = y <;> simp [hi]
        simp_rw [hy_expand]
        rw [Finset.sum_comm (s := (Finset.univ : Finset X)) (t := (Finset.univ : Finset (Fin m)))]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm (s := (Finset.univ : Finset X)) (t := (Finset.univ : Finset (Fin m)))]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : g i • x = g j • x
        · simp only [hij, ↓reduceIte]
          symm
          rw [Finset.sum_eq_single (g j • x)]
          · simp
          · intro y _ hy; simp [Ne.symm hy]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
        · simp only [hij, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun y _ ↦ ?_
          by_cases hi : g i • x = y
          · have hj : g j • x ≠ y := fun hj_eq ↦ hij (hi.trans hj_eq.symm)
            simp [hi, hj]
          · simp [hi]
      calc
        (∑ i : Fin m, ∑ j : Fin m, ∑ x : X,
            if g i • x = g j • x then c i * star (c j) else 0) =
            ∑ i : Fin m, ∑ x : X, ∑ j : Fin m,
              if g i • x = g j • x then c i * star (c j) else 0 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ x : X, ∑ i : Fin m, ∑ j : Fin m,
              if g i • x = g j • x then c i * star (c j) else 0 :=
            Finset.sum_comm
        _ = ∑ x : X, ∑ y : X, (Complex.normSq
              (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g i • x = y), c i) : ℂ) :=
            Finset.sum_congr rfl fun x _ ↦ hx_id x
    have hreal :
        ((∑ x : X, ∑ y : X,
          (Complex.normSq (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g i • x = y), c i) : ℂ)) /
            (Fintype.card X : ℂ)) =
          (((∑ x : X, ∑ y : X,
            Complex.normSq (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ g i • x = y), c i)) /
              (Fintype.card X : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hsum_eq, hreal]
    exact ⟨Complex.ofReal_im _, Complex.ofReal_re _ ▸ div_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _) hpos.le⟩

/-- For every nonempty finite $G$-set $X$, `PaperLib.MulAction.fixedPointTrace G X` is a
conjugation-invariant group trace on $G$ (`Group.IsGroupTrace`). -/
theorem isGroupTrace_fixedPointTrace [Nonempty X] :
    Group.IsGroupTrace (fixedPointTrace G X) := by
  rw [Group.isGroupTrace_iff]
  exact ⟨isPositiveType_fixedPointTrace G X, fixedPointTrace_one G X, fixedPointTrace_mul_comm G X⟩

end FixedPointTracePositiveType

end PaperLib.MulAction

/-! ### Transitive coset fixed-point traces, orbit decomposition, and coinduced traces -/

namespace PaperLib.Subgroup

open _root_.Subgroup

section CosetFixedTrace

variable {G : Type*} [Group G] (H : Subgroup G)

/-- For a subgroup $H \le G$, the transitive coset fixed-point trace
$\chi_{G / H} : G \to \mathbb{C}$ is `PaperLib.MulAction.fixedPointTrace G (G ⧸ H)`. -/
noncomputable def cosetFixedTrace (g : G) : ℂ :=
  PaperLib.MulAction.fixedPointTrace G (G ⧸ H) g

/-- Function-level definitional equality for `PaperLib.Subgroup.cosetFixedTrace`. -/
lemma cosetFixedTrace_def :
    cosetFixedTrace H = PaperLib.MulAction.fixedPointTrace G (G ⧸ H) := by
  funext g; dsimp only [cosetFixedTrace]

/-- Pointwise evaluation of `PaperLib.Subgroup.cosetFixedTrace`. -/
lemma cosetFixedTrace_apply (g : G) :
    cosetFixedTrace H g =
      ((Nat.card (MulAction.fixedBy (G ⧸ H) g) : ℂ) / (Nat.card (G ⧸ H) : ℂ)) := by
  dsimp only [cosetFixedTrace, PaperLib.MulAction.fixedPointTrace]

/-- When $G / H$ is infinite, `PaperLib.Subgroup.cosetFixedTrace` evaluates identically to $0$. -/
theorem cosetFixedTrace_of_infinite [Infinite (G ⧸ H)] (g : G) : cosetFixedTrace H g = 0 :=
  PaperLib.MulAction.fixedPointTrace_of_infinite G (G ⧸ H) g

/-- For any finite-index subgroup $H \le G$, `cosetFixedTrace H 1 = 1`. -/
theorem cosetFixedTrace_one [H.FiniteIndex] : cosetFixedTrace H 1 = 1 := by
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  exact PaperLib.MulAction.fixedPointTrace_one G (G ⧸ H)

/-- For any finite-index subgroup $H \le G$, `cosetFixedTrace H` is of positive type on $G$. -/
theorem isPositiveType_cosetFixedTrace [H.FiniteIndex] :
    Group.IsPositiveType (cosetFixedTrace H) := by
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  exact PaperLib.MulAction.isPositiveType_fixedPointTrace G (G ⧸ H)

/-- For any finite-index subgroup $H \le G$, `cosetFixedTrace H` is a group trace on $G$. -/
theorem isGroupTrace_cosetFixedTrace [H.FiniteIndex] :
    Group.IsGroupTrace (cosetFixedTrace H) := by
  have : Finite (G ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  exact PaperLib.MulAction.isGroupTrace_fixedPointTrace G (G ⧸ H)

end CosetFixedTrace

end PaperLib.Subgroup

namespace PaperLib.MulAction

open _root_.MulAction

section OrbitDecomposition

variable (G X : Type*) [Group G] [MulAction G X] [Fintype X]
  [Fintype (Quotient (MulAction.orbitRel G X))]

/-- **Orbit decomposition of fixed-point traces**: for any finite $G$-set $X$, the normalized
fixed-point trace $\chi_X$ decomposes over the orbit quotient $\Omega = X / G$ as
$\chi_X(g) = \sum_{\omega \in \Omega} \frac{[G : \mathrm{Stab}_G(\omega.\mathrm{out})]}{|X|}\,
\chi_{G / \mathrm{Stab}_G(\omega.\mathrm{out})}(g)$. -/
theorem fixedPointTrace_eq_sum_orbits (g : G) :
    fixedPointTrace G X g =
      ∑ ω : Quotient (MulAction.orbitRel G X),
        (((MulAction.stabilizer G ω.out).index : ℂ) / (Fintype.card X : ℂ)) *
          PaperLib.Subgroup.cosetFixedTrace (MulAction.stabilizer G ω.out) g := by
  classical
  rcases isEmpty_or_nonempty X with hEmpty | hNe
  · have : IsEmpty (Quotient (MulAction.orbitRel G X)) := ⟨fun ω ↦ hEmpty.false ω.out⟩
    rw [fixedPointTrace_of_isEmpty]; simp
  · let Ω := Quotient (MulAction.orbitRel G X)
    let S := Σ ω : Ω, G ⧸ MulAction.stabilizer G ω.out
    let φ : S → X := fun p ↦ MulAction.ofQuotientStabilizer G p.1.out p.2
    have hφ_bij : Function.Bijective φ := by
      refine ⟨?_, fun x ↦ ?_⟩
      · rintro ⟨ω₁, q₁⟩ ⟨ω₂, q₂⟩ hEq
        have horb (ω : Ω) (q : G ⧸ MulAction.stabilizer G ω.out) :
            (Quotient.mk'' (φ ⟨ω, q⟩) : Ω) = ω := by
          rcases MulAction.ofQuotientStabilizer_mem_orbit G ω.out q with ⟨g₀, hg₀⟩
          dsimp only [φ]
          rw [← hg₀]
          have hrel : MulAction.orbitRel G X (g₀ • ω.out) ω.out := ⟨g₀, rfl⟩
          exact (Quotient.sound' hrel).trans (Quotient.out_eq' ω)
        have hω : ω₁ = ω₂ :=
          (horb ω₁ q₁).symm.trans ((congrArg Quotient.mk'' hEq).trans (horb ω₂ q₂))
        subst hω
        exact congrArg (Sigma.mk ω₁) (MulAction.injective_ofQuotientStabilizer G ω₁.out hEq)
      · let ω : Ω := Quotient.mk'' x
        rcases Quotient.exact' (Quotient.out_eq' ω).symm with ⟨g₀, hg₀⟩
        exact ⟨⟨ω, (g₀ : G ⧸ MulAction.stabilizer G ω.out)⟩, hg₀⟩
    have hfinS : Finite S := Finite.of_equiv X (Equiv.ofBijective φ hφ_bij).symm
    have : ∀ ω : Ω, Finite (G ⧸ MulAction.stabilizer G ω.out) := fun ω ↦
      Finite.of_injective (fun q ↦ (⟨ω, q⟩ : S)) (fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2)
    have hcard_fix : Nat.card (MulAction.fixedBy X g) =
        ∑ ω : Ω, Nat.card (MulAction.fixedBy (G ⧸ MulAction.stabilizer G ω.out) g) := by
      let ψ : (Σ ω : Ω, MulAction.fixedBy (G ⧸ MulAction.stabilizer G ω.out) g) →
          MulAction.fixedBy X g := fun ⟨ω, ⟨q, hq⟩⟩ ↦
        ⟨φ ⟨ω, q⟩, by
          rw [MulAction.mem_fixedBy] at hq ⊢
          dsimp only [φ]; rw [← MulAction.ofQuotientStabilizer_smul, hq]⟩
      have hψ_bij : Function.Bijective ψ :=
        ⟨fun ⟨ω₁, ⟨q₁, _⟩⟩ ⟨ω₂, ⟨q₂, _⟩⟩ hEq ↦ by
            cases hφ_bij.1 (congrArg Subtype.val hEq); rfl,
          fun ⟨x, hx⟩ ↦ by
            obtain ⟨⟨ω, q⟩, rfl⟩ := hφ_bij.2 x
            refine ⟨⟨ω, ⟨q, ?_⟩⟩, rfl⟩
            rw [MulAction.mem_fixedBy] at hx ⊢
            exact MulAction.injective_ofQuotientStabilizer G ω.out
              (by rw [MulAction.ofQuotientStabilizer_smul]; exact hx)⟩
      have : ∀ ω : Ω, Finite (MulAction.fixedBy (G ⧸ MulAction.stabilizer G ω.out) g) :=
        fun _ ↦ Subtype.finite
      rw [← Nat.card_congr (Equiv.ofBijective ψ hψ_bij), Nat.card_sigma]
    rw [fixedPointTrace_apply, hcard_fix, Nat.card_eq_fintype_card, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    have hne_q : (Nat.card (G ⧸ MulAction.stabilizer G ω.out) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [PaperLib.Subgroup.cosetFixedTrace_apply, Subgroup.index_eq_card]
    field_simp [hne_q]

end OrbitDecomposition

end PaperLib.MulAction

namespace PaperLib.Subgroup

open _root_.Subgroup

section CoinducedTrace

variable {G : Type*} [Group G] {N : Subgroup G} {t : G ⧸ N → G}

/-- Given a normalized left-coset transversal $t : G / N \to G$ and $\varphi : N \to \mathbb{C}$,
the *coinduced trace* $\mathrm{Ind}_{N, t}^G(\varphi) : G \to \mathbb{C}$ averages
$\varphi(c_t(g, q))$ over the cosets $q \in G / N$ fixed by $g$ ($0$ when $G / N$ is infinite). -/
noncomputable def coinducedTrace (ht : IsNormalizedCosetTransversal N t) (φ : N → ℂ)
    (g : G) : ℂ := by
  classical
  exact (∑' q : G ⧸ N, if g • q = q then φ (cosetTransversalCocycle ht.coe_eq g q) else 0) /
    (Nat.card (G ⧸ N) : ℂ)

/-- Explicit formula for `PaperLib.Subgroup.coinducedTrace` under a `DecidablePred` instance. -/
lemma coinducedTrace_def (ht : IsNormalizedCosetTransversal N t) (φ : N → ℂ) (g : G)
    [DecidablePred fun q : G ⧸ N ↦ g • q = q] :
    coinducedTrace ht φ g =
      (∑' q : G ⧸ N, if g • q = q then φ (cosetTransversalCocycle ht.coe_eq g q) else 0) /
        (Nat.card (G ⧸ N) : ℂ) := by
  dsimp only [coinducedTrace]
  congr 2; ext q
  by_cases hq : g • q = q <;> simp [hq]

/-- Explicit finite-sum formula for `PaperLib.Subgroup.coinducedTrace` when $G / N$ is a
`Fintype`. -/
theorem coinducedTrace_eq_sum_div [Fintype (G ⧸ N)] [DecidableEq (G ⧸ N)]
    (ht : IsNormalizedCosetTransversal N t) (φ : N → ℂ) (g : G) :
    coinducedTrace ht φ g =
      (∑ q : G ⧸ N, if g • q = q then φ (cosetTransversalCocycle ht.coe_eq g q) else 0) /
        (Fintype.card (G ⧸ N) : ℂ) := by
  rw [coinducedTrace_def ht φ g, tsum_fintype, Nat.card_eq_fintype_card]

/-- When $G / N$ is infinite, `PaperLib.Subgroup.coinducedTrace` evaluates identically to $0$. -/
theorem coinducedTrace_of_infinite [Infinite (G ⧸ N)] (ht : IsNormalizedCosetTransversal N t)
    (φ : N → ℂ) (g : G) :
    coinducedTrace ht φ g = 0 := by
  classical
  rw [coinducedTrace_def ht φ g, Nat.card_eq_zero_of_infinite, Nat.cast_zero, div_zero]

/-- For a finite-index subgroup $N \le G$, `PaperLib.Subgroup.coinducedTrace` evaluates to
$\varphi(1)$ at $1 \in G$. -/
@[simp, grind =]
theorem coinducedTrace_one [N.FiniteIndex] (ht : IsNormalizedCosetTransversal N t) (φ : N → ℂ) :
    coinducedTrace ht φ 1 = φ 1 := by
  classical
  have : Finite (G ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  cases nonempty_fintype (G ⧸ N)
  have hne : (Fintype.card (G ⧸ N) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [coinducedTrace_eq_sum_div ht φ 1]
  simp [mul_div_cancel_left₀ _ hne]

/-- Coinducing the zero function produces the zero function on $G$. -/
@[simp, grind =]
theorem coinducedTrace_zero (ht : IsNormalizedCosetTransversal N t) :
    coinducedTrace ht 0 = 0 := by
  classical
  funext g
  rw [coinducedTrace_def ht 0 g]
  simp

/-- `PaperLib.Subgroup.coinducedTrace` is additive in $\varphi : N \to \mathbb{C}$. -/
theorem coinducedTrace_add (ht : IsNormalizedCosetTransversal N t) (φ ψ : N → ℂ) :
    coinducedTrace ht (φ + ψ) = coinducedTrace ht φ + coinducedTrace ht ψ := by
  classical
  funext g
  by_cases hfin : Finite (G ⧸ N)
  · cases nonempty_fintype (G ⧸ N)
    simp only [Pi.add_apply, coinducedTrace_eq_sum_div ht _ g, ← add_div,
      ← Finset.sum_add_distrib]
    refine congrArg (· / (Fintype.card (G ⧸ N) : ℂ)) (Finset.sum_congr rfl fun q _ ↦ ?_)
    split_ifs <;> simp
  · have : Infinite (G ⧸ N) := not_finite_iff_infinite.mp hfin
    simp [coinducedTrace_of_infinite ht _ g]

/-- `PaperLib.Subgroup.coinducedTrace` is $\mathbb{C}$-homogeneous in
$\varphi : N \to \mathbb{C}$. -/
theorem coinducedTrace_smul (ht : IsNormalizedCosetTransversal N t) (c : ℂ) (φ : N → ℂ) :
    coinducedTrace ht (c • φ) = c • coinducedTrace ht φ := by
  classical
  funext g
  by_cases hfin : Finite (G ⧸ N)
  · cases nonempty_fintype (G ⧸ N)
    simp only [Pi.smul_apply, smul_eq_mul, coinducedTrace_eq_sum_div ht _ g, mul_div_assoc',
      Finset.mul_sum]
    refine congrArg (· / (Fintype.card (G ⧸ N) : ℂ)) (Finset.sum_congr rfl fun q _ ↦ ?_)
    split_ifs <;> simp
  · have : Infinite (G ⧸ N) := not_finite_iff_infinite.mp hfin
    simp [coinducedTrace_of_infinite ht _ g]

/-- Coinducing the constant function $1 : N \to \mathbb{C}$ recovers
`PaperLib.Subgroup.cosetFixedTrace`. -/
@[simp, grind =]
theorem coinducedTrace_const_one (ht : IsNormalizedCosetTransversal N t) :
    coinducedTrace ht 1 = cosetFixedTrace N := by
  classical
  funext g
  by_cases hfin : Finite (G ⧸ N)
  · cases nonempty_fintype (G ⧸ N)
    rw [coinducedTrace_eq_sum_div ht 1 g, cosetFixedTrace_def,
      PaperLib.MulAction.fixedPointTrace_eq_filter_div_of_fintype G (G ⧸ N) g]
    simp [Finset.sum_boole]
  · have : Infinite (G ⧸ N) := not_finite_iff_infinite.mp hfin
    rw [coinducedTrace_of_infinite ht 1 g, cosetFixedTrace_of_infinite N g]

end CoinducedTrace

end PaperLib.Subgroup
