module

public import PaperLib.AlgebraicGeometry.Threefold.Basic
public import PaperLib.AlgebraicGeometry.Threefold.ReidBasket

/-!
# Orbifold $\mathbb{Q}$-Fano Baskets, Weil Class Torsion, and Polarized Threefolds

Kawamata–Viehweg orbifold $\mathbb{Q}$-Fano baskets over $T$ and Weil polarizations on projective
threefolds over $K$: (1) `OrbifoldFanoBasket`, `mapAddEquiv`, `eulerChar`, `fanoWeilIndex`, and
`IsKawamataViehweg`; (2) Serre duality, $r_k \le 24$, $\mathcal{D}(B)$ lattice, $T \hookrightarrow
\prod_k \mathbb{Z}/r_k\mathbb{Z}$, $q_{\mathbb{Q}} \le 4$ ($s = 0$), coprimality `List.TFAE`, and
$(p + 1)\sum_{k \in S_t} r_k = 24 p$; (3) `WeilFanoPolarization`, $-[K_X]$ divisibility `List.TFAE`,
smooth $\mathbb{P}^3_K$, Enriques–Fano $2$-torsion, and $\mathbb{A}^3_K$/$\mathbb{P}^2_K$.

## Main declarations
- `OrbifoldFanoBasket`, `OrbifoldFanoBasket.mapAddEquiv`, `OrbifoldFanoBasket.eulerChar`,
  `OrbifoldFanoBasket.fanoWeilIndex`, `OrbifoldFanoBasket.IsKawamataViehweg`,
  `OrbifoldFanoBasket.SatisfiesBogomolovMiyaoka`.
- `OrbifoldFanoBasket.IsKawamataViehweg.eulerChar_neg_qQ_M0`, `mem_divisibilityFinset_iff`,
  `combinedRestriction_injective`, `qQ_le_four_of_s_eq_zero`, `fanoWeilIndex_eq_qQ_tfae`,
  `prime_torsion_sum`.
- `WeilFanoPolarization`, `WeilFanoPolarization.IsPolarized`, `torsionToClassTorsionHom`,
  `torsionEquivClassTorsion`, `anticanonical_qQ_divisible_tfae`, `projectiveThreeFanoBasket`,
  `projectiveThreeFanoPolarization`, `enriquesFanoBasket`.
-/

@[expose] public section
universe u v
namespace AlgebraicGeometry
section OrbifoldBasketDefinitions
/-- Orbifold $\mathbb{Q}$-Fano basket $(q_{\mathbb{Q}}, A_X^3, \mathcal{B}, M_0, a, \rho)$. -/
structure OrbifoldFanoBasket (T : Type*) [AddCommGroup T] where
  /-- Orbifold $\mathbb{Q}$-Fano index $q_{\mathbb{Q}} \in \mathbb{N}$. -/
  qQ : ℕ
  /-- Self-intersection $A_X^3 \in \mathbb{Q}$ of the fundamental $\mathbb{Q}$-Cartier generator. -/
  a3 : ℚ
  /-- Number $s \in \mathbb{N}$ of terminal quotient points in the basket. -/
  s : ℕ
  /-- Indexed family $\mathcal{B} = (Q_0, \dots, Q_{s-1})$ of Reid terminal basket points. -/
  basket : Fin s → ReidBasketPoint
  /-- Canonical torsion class $M_0 \in T$ representing $[K_X] + q_{\mathbb{Q}}[A_X]$. -/
  M0 : T
  /-- Local canonical residues $a_k \in \mathbb{Z}$ of $[A_X]$ at $Q_k$. -/
  a : Fin s → ℤ
  /-- Local torsion restriction homomorphisms $\rho_k : T \to \mathbb{Z} / r_k\mathbb{Z}$. -/
  ρ : ∀ k : Fin s, T →+ ZMod (basket k).r

/-- Every additive commutative group $T$ admits at least two distinct `OrbifoldFanoBasket`s. -/
instance instNontrivialOrbifoldFanoBasket (T : Type*) [AddCommGroup T] : Nontrivial
    (OrbifoldFanoBasket T) := ⟨⟨1, 1, 0, Fin.elim0, 0, Fin.elim0, fun k ↦ k.elim0⟩,
    ⟨2, 1, 0, Fin.elim0, 0, Fin.elim0, fun k ↦ k.elim0⟩,
    fun h ↦ by have h' : (1 : ℕ) = 2 := congrArg OrbifoldFanoBasket.qQ h; omega⟩
namespace OrbifoldFanoBasket
section ExplicitBasket
variable {T T' T'' : Type*} [AddCommGroup T] [AddCommGroup T'] [AddCommGroup T'']
  (B : OrbifoldFanoBasket T)
/-- Combined local restriction $\rho : T \to \prod_{k=0}^{s-1} \mathbb{Z} / r_k\mathbb{Z}$. -/
def combinedRestriction : T →+ ∀ k : Fin B.s, ZMod (B.basket k).r := AddMonoidHom.pi B.ρ

/-- Definitional unfolding of `combinedRestriction`. -/
lemma combinedRestriction_def : B.combinedRestriction = AddMonoidHom.pi B.ρ := rfl

/-- Evaluating `combinedRestriction` at `t` and index `k` yields `B.ρ k t`. -/
@[simp, grind =] lemma combinedRestriction_apply (t k) : B.combinedRestriction t k = B.ρ k t := rfl

/-- Transport an orbifold $\mathbb{Q}$-Fano basket $B$ along $e : T \simeq_+ T'$. -/
def mapAddEquiv (e : T ≃+ T') : OrbifoldFanoBasket T' :=
  ⟨B.qQ, B.a3, B.s, B.basket, e B.M0, B.a, fun k ↦ (B.ρ k).comp e.symm.toAddMonoidHom⟩

/-- Definitional unfolding of `mapAddEquiv`. -/
lemma mapAddEquiv_def (e : T ≃+ T') : B.mapAddEquiv e =
  ⟨B.qQ, B.a3, B.s, B.basket, e B.M0, B.a, fun k ↦ (B.ρ k).comp e.symm.toAddMonoidHom⟩ := rfl

/-- Transporting a basket along the identity equivalence leaves it unchanged. -/
@[simp, grind =] lemma mapAddEquiv_refl : B.mapAddEquiv (AddEquiv.refl T) = B := by cases B; rfl

/-- Transporting a basket along two additive equivalences composes via `AddEquiv.trans`. -/
@[simp, grind =] lemma mapAddEquiv_trans (e₁ : T ≃+ T') (e₂ : T' ≃+ T'') :
    (B.mapAddEquiv e₁).mapAddEquiv e₂ = B.mapAddEquiv (e₁.trans e₂) := by cases B; rfl

/-- Anticanonical volume $(-K_X)^3 := q_{\mathbb{Q}}^3 A_X^3 \in \mathbb{Q}$. -/
def anticanonicalVolume : ℚ := (B.qQ : ℚ) ^ 3 * B.a3

/-- Definitional unfolding of `anticanonicalVolume`. -/
lemma anticanonicalVolume_def : B.anticanonicalVolume = (B.qQ : ℚ) ^ 3 * B.a3 := rfl

/-- Second Chern pairing $(-K_X) \cdot c_2(X) := 24 - \sum_{k=0}^{s-1} w_{\mathrm{BM}}(Q_k)$. -/
def c2Pairing : ℚ := 24 - ∑ k : Fin B.s, (B.basket k).bmWeight

/-- Definitional unfolding of `c2Pairing`. -/
lemma c2Pairing_def : B.c2Pairing = 24 - ∑ k : Fin B.s, (B.basket k).bmWeight := rfl

/-- The sum of Bogomolov–Miyaoka weights over `Fin B.s` equals
`basketBmWeight (List.ofFn B.basket)`. -/
lemma sum_bmWeight_eq_basketBmWeight : ∑ k : Fin B.s, (B.basket k).bmWeight =
    ReidBasketPoint.basketBmWeight (List.ofFn B.basket) := by
  rw [ReidBasketPoint.basketBmWeight_def, List.map_ofFn, List.sum_ofFn]; rfl

/-- Expression of `c2Pairing` in terms of `ReidBasketPoint.basketBmWeight`. -/
lemma c2Pairing_eq_sub_basketBmWeight :
    B.c2Pairing = 24 - ReidBasketPoint.basketBmWeight (List.ofFn B.basket) := by
  rw [c2Pairing_def, sum_bmWeight_eq_basketBmWeight]

/-- Global Gorenstein index $r(B) := \mathrm{lcm}_{0 \le k < s} r_k \in \mathbb{N}$. -/
def gorensteinIndex : ℕ := Finset.univ.lcm fun k : Fin B.s ↦ (B.basket k).r

/-- Definitional unfolding of `gorensteinIndex`. -/
lemma gorensteinIndex_def : B.gorensteinIndex = Finset.univ.lcm fun k ↦ (B.basket k).r := rfl

/-- Every local basket index `r_k` divides the global Gorenstein index `B.gorensteinIndex`. -/
lemma dvd_gorensteinIndex (k : Fin B.s) : (B.basket k).r ∣ B.gorensteinIndex :=
  Finset.dvd_lcm (Finset.mem_univ k)

/-- The global Gorenstein index divides `n` if and only if every local index `r_k` divides `n`. -/
@[grind =] lemma gorensteinIndex_dvd_iff (n : ℕ) :
    B.gorensteinIndex ∣ n ↔ ∀ k : Fin B.s, (B.basket k).r ∣ n := by simp [gorensteinIndex_def]

/-- Non-Cartier support $S_t := \{k \in \mathrm{Fin}\,s \mid \rho_k(t) \neq 0\}$ of $t \in T$. -/
def nonCartierSupport (t : T) : Finset (Fin B.s) := Finset.univ.filter fun k ↦ B.ρ k t ≠ 0

/-- Definitional unfolding of `nonCartierSupport`. -/
lemma nonCartierSupport_def (t : T) :
  B.nonCartierSupport t = Finset.univ.filter fun k ↦ B.ρ k t ≠ 0 := rfl

/-- Membership in `nonCartierSupport t` holds if and only if `B.ρ k t ≠ 0`. -/
@[simp, grind =] lemma mem_nonCartierSupport_iff (t : T) (k : Fin B.s) :
    k ∈ B.nonCartierSupport t ↔ B.ρ k t ≠ 0 := by simp [nonCartierSupport_def]

/-- The non-Cartier support of `0` is empty. -/
@[simp, grind =] lemma nonCartierSupport_zero : B.nonCartierSupport 0 = ∅ := by ext k; simp

/-- Negating a torsion class preserves its non-Cartier support. -/
@[simp, grind =] lemma nonCartierSupport_neg (t) :
    B.nonCartierSupport (-t) = B.nonCartierSupport t := by ext k; simp

/-- Scaling a torsion class by `u : ℕ` can only shrink its non-Cartier support. -/
lemma nonCartierSupport_nsmul_subset (u : ℕ) (t : T) :
    B.nonCartierSupport (u • t) ⊆ B.nonCartierSupport t := fun k hk ↦ by
  rw [mem_nonCartierSupport_iff] at hk ⊢; exact fun h0 ↦ hk (by rw [map_nsmul, h0, smul_zero])

/-- Guarded canonical lift $\overline{\rho_k(t)} \in \{0, \dots, r_k - 1\}$ ($0$ when $r_k = 0$). -/
def localLift (k : Fin B.s) (t : T) : ℕ := if (B.basket k).r = 0 then 0 else (B.ρ k t).val

/-- Definitional unfolding of `localLift`. -/
lemma localLift_def (k : Fin B.s) (t : T) :
  B.localLift k t = if (B.basket k).r = 0 then 0 else (B.ρ k t).val := rfl

/-- The guarded canonical lift of `0` is `0`. -/
@[simp, grind =] lemma localLift_zero (k : Fin B.s) : B.localLift k 0 = 0 := by simp [localLift_def]

/-- Local canonical residue $\iota_k(m, t) := m a_k + \overline{\rho_k(t)} \in \mathbb{Z}$. -/
def localResidue (k : Fin B.s) (m : ℤ) (t : T) : ℤ := m * B.a k + (B.localLift k t : ℤ)

/-- Definitional unfolding of `localResidue`. -/
lemma localResidue_def (k : Fin B.s) (m : ℤ) (t : T) :
  B.localResidue k m t = m * B.a k + (B.localLift k t : ℤ) := rfl

/-- At torsion class `0`, `localResidue k m 0` reduces to `m * B.a k`. -/
@[simp, grind =] lemma localResidue_zero_right (k m) : B.localResidue k m 0 = m * B.a k := by
  simp [localResidue_def]

/-- At multiple `m = 0`, `localResidue k 0 t` reduces to `(B.localLift k t : ℤ)`. -/
@[simp, grind =] lemma localResidue_zero_left (k t) : B.localResidue k 0 t = B.localLift k t := by
  simp [localResidue_def]

/-- Orbifold Riemann–Roch Euler characteristic $\chi(B; m, t) \in \mathbb{Q}$. -/
def eulerChar (m : ℤ) (t : T) : ℚ := 1 + (m : ℚ) * (m + B.qQ) * (2 * m + B.qQ) / 12 * B.a3 +
  (m : ℚ) / (12 * B.qQ) * B.c2Pairing + ∑ k, (B.basket k).weilCorrection (B.localResidue k m t)

/-- Definitional unfolding of `eulerChar`. -/
lemma eulerChar_def (m : ℤ) (t : T) : B.eulerChar m t = 1 + (m : ℚ) * (m + B.qQ) * (2 * m + B.qQ) /
  12 * B.a3 + (m : ℚ) / (12 * B.qQ) * B.c2Pairing +
  ∑ k, (B.basket k).weilCorrection (B.localResidue k m t) := rfl

/-- At `(0, 0)`, the orbifold Euler characteristic equals `1`. -/
@[simp, grind =] lemma eulerChar_zero_zero : B.eulerChar 0 0 = 1 := by simp [eulerChar_def]

/-- Divisibility finite set $\mathcal{D}(B) \subseteq [1, q_{\mathbb{Q}}]$. -/
noncomputable def divisibilityFinset : Finset ℕ := by
  classical exact (Finset.Icc 1 B.qQ).filter fun k ↦ k ∣ B.qQ ∧ ∃ t : T, k • t = B.M0

/-- Definitional unfolding of `divisibilityFinset`. -/
lemma divisibilityFinset_def : B.divisibilityFinset =
  by classical exact (Finset.Icc 1 B.qQ).filter fun k ↦ k ∣ B.qQ ∧ ∃ t : T, k • t = B.M0 := rfl

/-- Membership characterization of `divisibilityFinset`. -/
@[grind =] lemma mem_divisibilityFinset_iff (k : ℕ) :
    k ∈ B.divisibilityFinset ↔ 1 ≤ k ∧ k ≤ B.qQ ∧ k ∣ B.qQ ∧ ∃ t : T, k • t = B.M0 := by
  classical simp [divisibilityFinset_def, and_assoc]

/-- Fano–Weil index $q_{\mathrm{W}}(B) := \sup \mathcal{D}(B) \in \mathbb{N}$. -/
noncomputable def fanoWeilIndex : ℕ := B.divisibilityFinset.sup id

/-- Definitional unfolding of `fanoWeilIndex`. -/
lemma fanoWeilIndex_def : B.fanoWeilIndex = B.divisibilityFinset.sup id := rfl

/-- On a subsingleton torsion group with $1 \le q_{\mathbb{Q}}$,
$q_{\mathrm{W}}(B) = q_{\mathbb{Q}}$. -/
lemma fanoWeilIndex_eq_qQ_of_subsingleton [Subsingleton T] (hq : 1 ≤ B.qQ) :
    B.fanoWeilIndex = B.qQ := le_antisymm
  (Finset.sup_le fun k hk ↦ (B.mem_divisibilityFinset_iff k).mp hk |>.2.1)
  (Finset.le_sup (f := id) ((B.mem_divisibilityFinset_iff B.qQ).mpr ⟨hq, le_rfl, dvd_rfl, 0,
    Subsingleton.elim _ _⟩))

/-- Section count $h^0_{\mathrm{RR}}(B; n, t) := \max(0, \lfloor\chi(B; n, t)\rfloor)$. -/
def h0RR (n : ℤ) (t : T) : ℕ := (⌊B.eulerChar n t⌋).toNat

/-- Definitional unfolding of `h0RR`. -/
lemma h0RR_def (n : ℤ) (t : T) : B.h0RR n t = (⌊B.eulerChar n t⌋).toNat := rfl

/-- Maximal Riemann–Roch section count $p_n(B) := \sup_{t \in T} h^0_{\mathrm{RR}}(B; n, t)$. -/
noncomputable def pn (n : ℤ) : ℕ := sSup (Set.range fun t : T ↦ B.h0RR n t)

/-- Definitional unfolding of `pn`. -/
lemma pn_def (n : ℤ) : B.pn n = sSup (Set.range fun t : T ↦ B.h0RR n t) := rfl

/-- For finite $T$, the range of `B.h0RR n` is bounded above. -/
lemma bddAbove_range_h0RR [Finite T] (n : ℤ) : BddAbove (Set.range fun t : T ↦ B.h0RR n t) :=
  (Set.finite_range _).bddAbove

/-- For finite $T$, every twisted section count `B.h0RR n t` is bounded above by `B.pn n`. -/
lemma h0RR_le_pn_of_finite [Finite T] (n : ℤ) (t : T) : B.h0RR n t ≤ B.pn n :=
  le_csSup (B.bddAbove_range_h0RR n) ⟨t, rfl⟩

/-- On a subsingleton torsion group, `B.pn n` equals `B.h0RR n 0`. -/
lemma pn_eq_h0RR_zero_of_subsingleton [Subsingleton T] (n : ℤ) : B.pn n = B.h0RR n 0 := by
  have hrange : (Set.range fun t : T ↦ B.h0RR n t) = {B.h0RR n 0} := by
    ext x; simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨t, ht⟩ ↦ by rw [← ht, Subsingleton.elim t 0], fun hx ↦ ⟨0, hx.symm⟩⟩
  rw [pn_def, hrange, csSup_singleton]

/-- Genus $g(B) := \chi(B; q_{\mathbb{Q}}, -M_0) - 2 \in \mathbb{Q}$. -/
def genus : ℚ := B.eulerChar (B.qQ : ℤ) (-B.M0) - 2

/-- Definitional unfolding of `genus`. -/
lemma genus_def : B.genus = B.eulerChar (B.qQ : ℤ) (-B.M0) - 2 := rfl

/-- **Kawamata–Viehweg orbifold $\mathbb{Q}$-Fano basket predicate**. -/
def IsKawamataViehweg : Prop := (1 ≤ B.qQ ∧ 0 < B.a3 ∧ (∀ k, (B.basket k).IsWellFormed) ∧
    ∑ k, (B.basket k).bmWeight < 24) ∧ (∀ k, (1 + (B.qQ : ℤ) * B.a k) ≡ B.localLift k B.M0
    [ZMOD (B.basket k).r]) ∧ ((∀ t : T, t ≠ 0 → B.eulerChar 0 t = 0) ∧
    ∀ n : ℕ, 1 ≤ n → n < B.qQ → ∀ t, B.eulerChar (-n) t = 0) ∧ ∀ (n : ℕ) (t : T), ∃ c : ℕ,
    B.eulerChar n t = c

/-- Definitional characterization of `IsKawamataViehweg`. -/
@[grind =] lemma isKawamataViehweg_iff : B.IsKawamataViehweg ↔ (1 ≤ B.qQ ∧ 0 < B.a3 ∧
    (∀ k, (B.basket k).IsWellFormed) ∧ ∑ k, (B.basket k).bmWeight < 24) ∧
    (∀ k, (1 + (B.qQ : ℤ) * B.a k) ≡ B.localLift k B.M0 [ZMOD (B.basket k).r]) ∧
    ((∀ t : T, t ≠ 0 → B.eulerChar 0 t = 0) ∧ ∀ n : ℕ, 1 ≤ n → n < B.qQ → ∀ t,
      B.eulerChar (-n) t = 0) ∧ ∀ (n : ℕ) (t : T), ∃ c : ℕ, B.eulerChar n t = c := Iff.rfl

/-- Kawamata's Bogomolov–Miyaoka inequality $(-K_X)^3 \le 3 (-K_X) \cdot c_2(X)$. -/
def SatisfiesBogomolovMiyaoka : Prop := B.anticanonicalVolume ≤ 3 * B.c2Pairing

/-- Definitional characterization of `SatisfiesBogomolovMiyaoka`. -/
@[simp, grind =] lemma satisfiesBogomolovMiyaoka_iff :
  B.SatisfiesBogomolovMiyaoka ↔ B.anticanonicalVolume ≤ 3 * B.c2Pairing := Iff.rfl
section MapAddEquiv
variable (e : T ≃+ T')
/-- Transporting along `e` preserves the orbifold index `qQ`. -/
@[simp, grind =] lemma mapAddEquiv_qQ : (B.mapAddEquiv e).qQ = B.qQ := rfl

/-- Transporting along `e` preserves the self-intersection `a3`. -/
@[simp, grind =] lemma mapAddEquiv_a3 : (B.mapAddEquiv e).a3 = B.a3 := rfl

/-- Transporting along `e` preserves the number of basket points `s`. -/
@[simp, grind =] lemma mapAddEquiv_s : (B.mapAddEquiv e).s = B.s := rfl

/-- Transporting along `e` preserves the family of Reid basket points. -/
@[simp, grind =] lemma mapAddEquiv_basket : (B.mapAddEquiv e).basket = B.basket := rfl

/-- Transporting along `e` maps the canonical torsion class `M0` to `e B.M0`. -/
@[simp, grind =] lemma mapAddEquiv_M0 : (B.mapAddEquiv e).M0 = e B.M0 := rfl

/-- Transporting along `e` preserves the local canonical residues `a`. -/
@[simp, grind =] lemma mapAddEquiv_a : (B.mapAddEquiv e).a = B.a := rfl

/-- Transporting along `e` precomposes each local restriction `ρ k` with `e.symm`. -/
@[simp, grind =] lemma mapAddEquiv_ρ (k : Fin B.s) :
  (B.mapAddEquiv e).ρ k = (B.ρ k).comp e.symm.toAddMonoidHom := rfl

/-- Pointwise evaluation of `(B.mapAddEquiv e).ρ k` at `t'`. -/
@[grind =] lemma mapAddEquiv_ρ_apply (k t') : (B.mapAddEquiv e).ρ k t' = B.ρ k (e.symm t') := rfl

/-- Transporting along `e` preserves `anticanonicalVolume`. -/
@[simp, grind =] lemma mapAddEquiv_anticanonicalVolume :
  (B.mapAddEquiv e).anticanonicalVolume = B.anticanonicalVolume := rfl

/-- Transporting along `e` preserves `c2Pairing`. -/
@[simp, grind =] lemma mapAddEquiv_c2Pairing : (B.mapAddEquiv e).c2Pairing = B.c2Pairing := rfl

/-- Transporting along `e` preserves `gorensteinIndex`. -/
@[simp, grind =] lemma mapAddEquiv_gorensteinIndex :
  (B.mapAddEquiv e).gorensteinIndex = B.gorensteinIndex := rfl

/-- Transporting along `e` pulls back `nonCartierSupport` via `e.symm`. -/
@[simp, grind =] lemma mapAddEquiv_nonCartierSupport (t') :
  (B.mapAddEquiv e).nonCartierSupport t' = B.nonCartierSupport (e.symm t') := rfl

/-- Transporting along `e` pulls back `localLift` via `e.symm`. -/
@[simp, grind =] lemma mapAddEquiv_localLift (k : Fin B.s) (t' : T') :
  (B.mapAddEquiv e).localLift k t' = B.localLift k (e.symm t') := rfl

/-- Transporting along `e` pulls back `localResidue` via `e.symm`. -/
@[simp, grind =] lemma mapAddEquiv_localResidue (k m t') :
  (B.mapAddEquiv e).localResidue k m t' = B.localResidue k m (e.symm t') := rfl

/-- Transporting along `e` pulls back `eulerChar` via `e.symm`. -/
@[simp, grind =] lemma mapAddEquiv_eulerChar (m t') :
  (B.mapAddEquiv e).eulerChar m t' = B.eulerChar m (e.symm t') := rfl

/-- Transporting along `e` preserves `divisibilityFinset`. -/
@[simp, grind =] lemma mapAddEquiv_divisibilityFinset :
    (B.mapAddEquiv e).divisibilityFinset = B.divisibilityFinset := by
  ext k; simp only [mem_divisibilityFinset_iff, mapAddEquiv_qQ, mapAddEquiv_M0]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨t', ht'⟩ ↦ ⟨e.symm t', by simpa using congrArg e.symm ht'⟩,
      fun ⟨t, ht⟩ ↦ ⟨e t, by rw [← map_nsmul, ht]⟩⟩

/-- Transporting along `e` preserves `fanoWeilIndex`. -/
@[simp, grind =] lemma mapAddEquiv_fanoWeilIndex :
  (B.mapAddEquiv e).fanoWeilIndex = B.fanoWeilIndex := by simp [fanoWeilIndex_def]

/-- Transporting along `e` pulls back `h0RR` via `e.symm`. -/
@[simp, grind =] lemma mapAddEquiv_h0RR (n t') :
  (B.mapAddEquiv e).h0RR n t' = B.h0RR n (e.symm t') := rfl

/-- Transporting along `e` preserves the maximal section count `pn`. -/
@[simp, grind =] lemma mapAddEquiv_pn (n : ℤ) : (B.mapAddEquiv e).pn n = B.pn n := by
  rw [pn_def, pn_def]; exact congrArg sSup (e.symm.surjective.range_comp (B.h0RR n))

/-- Transporting along `e` preserves `genus`. -/
@[simp, grind =] lemma mapAddEquiv_genus : (B.mapAddEquiv e).genus = B.genus := by simp [genus_def]

/-- Transporting along `e` preserves and reflects `IsKawamataViehweg`. -/
@[grind =] lemma mapAddEquiv_isKawamataViehweg_iff :
    (B.mapAddEquiv e).IsKawamataViehweg ↔ B.IsKawamataViehweg := by
  simp only [isKawamataViehweg_iff, mapAddEquiv_qQ, mapAddEquiv_a3, mapAddEquiv_s,
    mapAddEquiv_basket, mapAddEquiv_M0, mapAddEquiv_a, mapAddEquiv_localLift,
    AddEquiv.symm_apply_apply, mapAddEquiv_eulerChar]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr (and_congr ?_ ?_) ?_
  · exact ⟨fun h t ht ↦ by simpa using h (e t) (by simpa using ht),
      fun h t' ht' ↦ h (e.symm t') (by simpa using ht')⟩
  · exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
      ⟨fun h t ↦ by simpa using h (e t), fun h t' ↦ h (e.symm t')⟩
  · exact forall_congr' fun _ ↦ ⟨fun h t ↦ by simpa using h (e t), fun h t' ↦ h (e.symm t')⟩

/-- Transporting along `e` preserves and reflects `SatisfiesBogomolovMiyaoka`. -/
@[grind =] lemma mapAddEquiv_satisfiesBogomolovMiyaoka_iff :
  (B.mapAddEquiv e).SatisfiesBogomolovMiyaoka ↔ B.SatisfiesBogomolovMiyaoka := Iff.rfl
end MapAddEquiv
end ExplicitBasket
section ImplicitBasket
variable {T : Type*} [AddCommGroup T] {B : OrbifoldFanoBasket T} {k : Fin B.s}
/-- For an empty basket (`B.s = 0`), `B.c2Pairing` equals `24`. -/
lemma c2Pairing_of_s_eq_zero (hs : B.s = 0) : B.c2Pairing = 24 := by
  have : IsEmpty (Fin B.s) := hs ▸ Fin.isEmpty; simp [c2Pairing_def]

/-- For an empty basket (`B.s = 0`), `B.gorensteinIndex` equals `1`. -/
lemma gorensteinIndex_eq_one_of_s_eq_zero (hs : B.s = 0) : B.gorensteinIndex = 1 := by
  have : IsEmpty (Fin B.s) := hs ▸ Fin.isEmpty; simp [gorensteinIndex_def]

/-- When the local index `(B.basket k).r` is positive, `localLift k t` equals `(B.ρ k t).val`. -/
lemma localLift_of_r_pos (hr : 0 < (B.basket k).r) (t : T) : B.localLift k t = (B.ρ k t).val :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hr.ne'

/-- When `(B.basket k).r > 0`, `B.localLift k t < (B.basket k).r`. -/
lemma localLift_lt (hr : 0 < (B.basket k).r) (t : T) : B.localLift k t < (B.basket k).r := by
  have : NeZero (B.basket k).r := ⟨hr.ne'⟩; rw [B.localLift_of_r_pos hr]; exact ZMod.val_lt _

/-- Outside `B.nonCartierSupport t`, `B.localLift k t` vanishes. -/
lemma localLift_eq_zero_of_not_mem_nonCartierSupport {t : T} (hk : k ∉ B.nonCartierSupport t) :
    B.localLift k t = 0 := by
  rw [mem_nonCartierSupport_iff, not_not] at hk; simp [localLift_def, hk]

/-- When `(B.basket k).r > 0`, `B.localLift k t = 0` if and only if `B.ρ k t = 0`. -/
lemma localLift_eq_zero_iff (hr : 0 < (B.basket k).r) (t : T) :
    B.localLift k t = 0 ↔ B.ρ k t = 0 := by
  have : NeZero (B.basket k).r := ⟨hr.ne'⟩; rw [B.localLift_of_r_pos hr, ZMod.val_eq_zero]

/-- When `(B.basket k).r > 0`, casting `B.localLift k t` back into `ZMod (B.basket k).r` recovers
`B.ρ k t`. -/
lemma natCast_localLift_eq_ρ (hr : 0 < (B.basket k).r) (t : T) :
    (B.localLift k t : ZMod (B.basket k).r) = B.ρ k t := by
  have : NeZero (B.basket k).r := ⟨hr.ne'⟩; rw [B.localLift_of_r_pos hr, ZMod.natCast_zmod_val]

/-- When `(B.basket k).r > 0`, `B.localLift k (u • t)` is `(u * B.localLift k t) % (B.basket k).r`.
-/
lemma localLift_nsmul_of_r_pos (hr : 0 < (B.basket k).r) (u : ℕ) (t : T) :
    B.localLift k (u • t) = (u * B.localLift k t) % (B.basket k).r := by
  have : NeZero (B.basket k).r := ⟨hr.ne'⟩; rw [B.localLift_of_r_pos hr, B.localLift_of_r_pos hr]
  conv_lhs => rw [map_nsmul, ← ZMod.natCast_zmod_val (B.ρ k t), nsmul_eq_mul, ← Nat.cast_mul,
    ZMod.val_natCast]

/-- For `(B.basket k).r > 0`, evaluating `weilCorrection` at `localResidue k m (z • t)` agrees
with evaluating it at `m * B.a k + z * B.localLift k t`. -/
lemma weilCorrection_localResidue_zsmul (hr : 0 < (B.basket k).r) (m z : ℤ) (t : T) :
    (B.basket k).weilCorrection (B.localResidue k m (z • t)) =
      (B.basket k).weilCorrection (m * B.a k + z * B.localLift k t) := by
  have : NeZero (B.basket k).r := ⟨hr.ne'⟩; refine (B.basket k).weilCorrection_congr_emod ?_
  change B.localResidue k m (z • t) ≡ m * B.a k + z * (B.localLift k t : ℤ)
    [ZMOD ((B.basket k).r : ℤ)]
  rw [localResidue_def]
  refine Int.ModEq.add_left (m * B.a k) ((ZMod.intCast_eq_intCast_iff _ _ _).mp ?_)
  push_cast; rw [B.natCast_localLift_eq_ρ hr, B.natCast_localLift_eq_ρ hr, map_zsmul, zsmul_eq_mul]

/-- If `B.eulerChar n t = c` for `c : ℕ`, then `B.h0RR n t = c`. -/
lemma h0RR_of_eulerChar_eq_natCast {n : ℤ} {t : T} {c : ℕ} (h : B.eulerChar n t = (c : ℚ)) : B.h0RR
    n t = c := by rw [h0RR_def, h, Int.floor_natCast, Int.toNat_natCast]

/-- If `B.eulerChar n t ≤ 0`, then `B.h0RR n t = 0`. -/
lemma h0RR_eq_zero_of_eulerChar_nonpos {n : ℤ} {t : T} (h : B.eulerChar n t ≤ 0) : B.h0RR n t = 0 :=
  Int.toNat_of_nonpos (Int.floor_le_iff.mpr (by simpa using lt_of_le_of_lt h zero_lt_one))

/-- **Twist difference formula**: $\chi(B; m, t) - \chi(B; m, 0)$ sums over $k \in S_t$. -/
theorem eulerChar_sub_eulerChar_zero (B : OrbifoldFanoBasket T) (m : ℤ) (t : T) :
    B.eulerChar m t - B.eulerChar m 0 = ∑ k ∈ B.nonCartierSupport t,
      ((B.basket k).weilCorrection (B.localResidue k m t) -
        (B.basket k).weilCorrection (m * B.a k)) := by
  have hsub : B.eulerChar m t - B.eulerChar m 0 = ∑ k, ((B.basket k).weilCorrection
      (B.localResidue k m t) - (B.basket k).weilCorrection (m * B.a k)) := by
    conv_rhs => rw [Finset.sum_sub_distrib]
    rw [eulerChar_def, eulerChar_def]; simp only [localResidue_zero_right]; ring
  rw [hsub]; refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
  simp [localResidue_def, B.localLift_eq_zero_of_not_mem_nonCartierSupport hk]

/-- At $m = 0$, $\chi(B; 0, t) = 1 + \sum_{k \in S_t} c_{Q_k}(\overline{\rho_k(t)})$. -/
theorem eulerChar_zero_left (B : OrbifoldFanoBasket T) (t : T) : B.eulerChar 0 t = 1 + ∑ k ∈
    B.nonCartierSupport t, (B.basket k).weilCorrection (B.localLift k t : ℤ) := by
  have h := B.eulerChar_sub_eulerChar_zero 0 t; rw [eulerChar_zero_zero] at h
  simp only [localResidue_zero_left, zero_mul, ReidBasketPoint.weilCorrection_zero, sub_zero] at h
  linarith

/-- **$L$-periodicity polynomial difference formula** when $\forall k,\; r_k \mid L$. -/
theorem eulerChar_add_sub_of_dvd (B : OrbifoldFanoBasket T) (m : ℤ) (L : ℕ) (t : T)
    (hL : ∀ k, (B.basket k).r ∣ L) : B.eulerChar (m + L) t - B.eulerChar m t =
      (L : ℚ) * B.a3 / 2 * m * (m + L + B.qQ) +
        (L : ℚ) * (2 * (L : ℚ) ^ 2 + 3 * L * B.qQ + (B.qQ : ℚ) ^ 2) / 12 * B.a3 +
        (L : ℚ) / (12 * B.qQ) * B.c2Pairing := by
  have hs : ∑ k, (B.basket k).weilCorrection (B.localResidue k (m + L) t) =
      ∑ k, (B.basket k).weilCorrection (B.localResidue k m t) := Finset.sum_congr rfl fun k _ ↦ by
    obtain ⟨c, hc⟩ := hL k
    rw [show B.localResidue k (m + L) t = B.localResidue k m t + (c * B.a k) * (B.basket k).r by
      rw [localResidue_def, localResidue_def, hc]; push_cast; ring,
      ReidBasketPoint.weilCorrection_add_mul_r]
  rw [eulerChar_def, eulerChar_def, hs]; push_cast; ring

/-- **Periodic non-negative integrality criterion** for $\chi(B; n, t) \in \mathbb{N}$. -/
theorem forall_exists_nat_eulerChar_of_period (B : OrbifoldFanoBasket T) {L : ℕ} (hL : 0 < L) (hbase
    : ∀ n : ℕ, n < L → ∀ t : T, ∃ c : ℕ, B.eulerChar (n : ℤ) t = (c : ℚ)) (hstep : ∀ (n : ℕ) (t :
    T), ∃ d : ℕ, B.eulerChar ((n + L : ℕ) : ℤ) t - B.eulerChar (n : ℤ) t = (d : ℚ)) : ∀ (n : ℕ) (t :
    T), ∃ c : ℕ, B.eulerChar (n : ℤ) t = (c : ℚ) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t; by_cases hlt : n < L
    · exact hbase n hlt t
    · have hge : L ≤ n := Nat.le_of_not_lt hlt
      obtain ⟨c₀, hc₀⟩ := ih (n - L) (Nat.sub_lt (by omega) hL) t
      obtain ⟨d, hd⟩ := hstep (n - L) t; rw [Nat.sub_add_cancel hge] at hd
      exact ⟨c₀ + d, by push_cast; linarith⟩
end ImplicitBasket
end OrbifoldFanoBasket
end OrbifoldBasketDefinitions
section TorsionFinitenessAndIndices
namespace OrbifoldFanoBasket.IsKawamataViehweg
section UnconditionalHelpers
variable {T : Type*} [AddCommGroup T] {B : OrbifoldFanoBasket T}
private lemma coprime_lcm_of_forall {α : Type*} (s : Finset α) (q : ℕ) (f : α → ℕ) (h : ∀ x ∈ s,
    Nat.Coprime q (f x)) : Nat.Coprime q (s.lcm f) := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.lcm_insert]; exact Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul _ _)
      ((h a (Finset.mem_insert_self a s)).mul_right
        (ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx)))

/-- `B.qQ` is coprime to `B.gorensteinIndex` iff it is coprime to every local basket index `r_k`.
-/
theorem coprime_gorensteinIndex_iff_forall_coprime_r :
    B.qQ.Coprime B.gorensteinIndex ↔ ∀ k, B.qQ.Coprime (B.basket k).r :=
  ⟨fun h k ↦ h.coprime_dvd_right (B.dvd_gorensteinIndex k),
    fun h ↦ coprime_lcm_of_forall Finset.univ B.qQ _ fun k _ ↦ h k⟩

/-- For `t` of prime additive order and `k ∈ B.nonCartierSupport t`, `B.ρ k t` has the same
additive order as `t`. -/
lemma addOrderOf_ρ_eq_of_mem_nonCartierSupport {t : T} (hp : Nat.Prime (addOrderOf t)) {k : Fin B.s}
    (hk : k ∈ B.nonCartierSupport t) : addOrderOf (B.ρ k t) = addOrderOf t := by
  have hdvd : addOrderOf (B.ρ k t) ∣ addOrderOf t :=
    addOrderOf_dvd_of_nsmul_eq_zero (by rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero])
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | heq
  · exfalso; have h0 := addOrderOf_nsmul_eq_zero (B.ρ k t); rw [h1, one_nsmul] at h0
    exact (B.mem_nonCartierSupport_iff t k).mp hk h0
  · exact heq

/-- For $t \in T$ of prime order $p$ and $k \in S_t$, $p \mid r_k$. -/
theorem dvd_r_of_mem_nonCartierSupport_of_prime {t : T} (hp : Nat.Prime (addOrderOf t)) {k : Fin
    B.s} (hk : k ∈ B.nonCartierSupport t) : addOrderOf t ∣ (B.basket k).r := by
  rw [← addOrderOf_ρ_eq_of_mem_nonCartierSupport hp hk]
  exact addOrderOf_dvd_of_nsmul_eq_zero (by rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul])
end UnconditionalHelpers
section KawamataViehwegConsequences
variable {T : Type*} [AddCommGroup T] {B : OrbifoldFanoBasket T} (hB : B.IsKawamataViehweg)
include hB
/-- In a Kawamata–Viehweg basket, the orbifold index satisfies `1 ≤ B.qQ`. -/
lemma one_le_qQ : 1 ≤ B.qQ := hB.1.1

/-- In a Kawamata–Viehweg basket, the orbifold index `B.qQ` is positive. -/
lemma qQ_pos : 0 < B.qQ := hB.one_le_qQ

/-- In a Kawamata–Viehweg basket, the self-intersection `B.a3` is positive. -/
lemma a3_pos : 0 < B.a3 := hB.1.2.1

/-- Every terminal basket point `B.basket k` in a Kawamata–Viehweg basket is well-formed. -/
lemma isWellFormed_basket (k : Fin B.s) : (B.basket k).IsWellFormed := hB.1.2.2.1 k

/-- Every local basket index `(B.basket k).r` in a Kawamata–Viehweg basket satisfies `2 ≤ r_k`. -/
lemma two_le_r (k : Fin B.s) : 2 ≤ (B.basket k).r := (hB.isWellFormed_basket k).two_le_r

/-- Every local basket index `(B.basket k).r` in a Kawamata–Viehweg basket is positive. -/
lemma r_pos (k : Fin B.s) : 0 < (B.basket k).r := (hB.isWellFormed_basket k).r_pos

/-- The total Bogomolov–Miyaoka weight of a Kawamata–Viehweg basket is strictly less than `24`. -/
lemma sum_bmWeight_lt_twenty_four : ∑ k : Fin B.s, (B.basket k).bmWeight < 24 := hB.1.2.2.2

/-- In a Kawamata–Viehweg basket, the second Chern pairing `B.c2Pairing` is strictly positive. -/
lemma c2Pairing_pos : 0 < B.c2Pairing := sub_pos.mpr hB.sum_bmWeight_lt_twenty_four

/-- Kawamata's local congruence
$1 + q_{\mathbb{Q}} a_k \equiv \overline{\rho_k(M_0)} \pmod{r_k}$. -/
lemma kawamata_modEq (k) : (1 + (B.qQ : ℤ) * B.a k) ≡ B.localLift k B.M0 [ZMOD (B.basket k).r] :=
  hB.2.1 k

/-- Vanishing of the degree-`0` Euler characteristic at every nonzero torsion element `t`. -/
lemma eulerChar_zero_of_ne_zero {t : T} (ht : t ≠ 0) : B.eulerChar 0 t = 0 := hB.2.2.1.1 t ht

/-- Kawamata–Viehweg vanishing of `B.eulerChar (-n) t` for `1 ≤ n < B.qQ`. -/
lemma eulerChar_neg_of_lt_qQ {n : ℕ} (h1 : 1 ≤ n) (hq : n < B.qQ) (t) : B.eulerChar (-n) t = 0 :=
  hB.2.2.1.2 n h1 hq t

/-- For every `n : ℕ` and `t : T`, `B.eulerChar n t` is a natural number. -/
lemma exists_nat_eulerChar (n : ℕ) (t : T) : ∃ c : ℕ, B.eulerChar n t = c := hB.2.2.2 n t

/-- In a Kawamata–Viehweg basket, `B.anticanonicalVolume` is strictly positive. -/
lemma anticanonicalVolume_pos : 0 < B.anticanonicalVolume := by
  rw [anticanonicalVolume_def]; have hq : (0 : ℚ) < B.qQ := by exact_mod_cast hB.qQ_pos
  have ha := hB.a3_pos; positivity

/-- Transporting a Kawamata–Viehweg basket along an additive equivalence preserves the property. -/
lemma mapAddEquiv {T' : Type*} [AddCommGroup T'] (e : T ≃+ T') :
    (B.mapAddEquiv e).IsKawamataViehweg := (B.mapAddEquiv_isKawamataViehweg_iff e).mpr hB

/-- Every terminal quotient point in a Kawamata–Viehweg basket satisfies $r_k \le 24$. -/
theorem r_le_twenty_four (k : Fin B.s) : (B.basket k).r ≤ 24 := by
  have hle := Finset.single_le_sum (fun i _ ↦ (B.basket i).bmWeight_nonneg_of_one_le
    (hB.isWellFormed_basket i).one_le_r) (Finset.mem_univ k)
  exact (B.basket k).r_le_twenty_four_of_bmWeight_lt (hB.two_le_r k)
    (lt_of_le_of_lt hle hB.sum_bmWeight_lt_twenty_four)

/-- **Serre duality at the canonical twist**: $\chi(B; -q_{\mathbb{Q}}, M_0) = -1$. -/
theorem eulerChar_neg_qQ_M0 : B.eulerChar (-B.qQ) B.M0 = -1 := by
  have hq_ne : (B.qQ : ℚ) ≠ 0 := by exact_mod_cast hB.qQ_pos.ne'
  have hc : ∀ k, (B.basket k).weilCorrection (B.localResidue k (-B.qQ) B.M0) =
      -(B.basket k).bmWeight / 12 := fun k ↦ by
    rw [(B.basket k).weilCorrection_congr_emod (i₂ := 1) (by
        simpa [Int.ModEq, localResidue_def, add_comm, add_left_comm, add_assoc] using
          (hB.kawamata_modEq k).symm.add_right (-(B.qQ : ℤ) * B.a k)),
      (B.basket k).weilCorrection_one_of_two_le (hB.two_le_r k)]
  rw [eulerChar_def, c2Pairing_def, Finset.sum_congr rfl fun k _ ↦ hc k, ← Finset.sum_div,
    Finset.sum_neg_distrib]; push_cast; field_simp [hq_ne]; ring

/-- Explicit genus formula for any Kawamata–Viehweg basket via Kawamata's congruence. -/
theorem genus_eq : B.genus = B.anticanonicalVolume / 2 + B.c2Pairing / 12 +
    (∑ k, (B.basket k).weilCorrection (-1)) - 1 := by
  have hq_ne : (B.qQ : ℚ) ≠ 0 := by exact_mod_cast hB.qQ_pos.ne'
  have hc : ∀ k, (B.basket k).weilCorrection (B.localResidue k B.qQ (-B.M0)) =
      (B.basket k).weilCorrection (-1) := fun k ↦ by
    have hn := B.weilCorrection_localResidue_zsmul (hB.r_pos k) B.qQ (-1) B.M0
    rw [neg_one_smul] at hn; rw [hn]; refine (B.basket k).weilCorrection_congr_emod ?_
    simpa [Int.ModEq, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      (hB.kawamata_modEq k).add_right (-1 - B.localLift k B.M0)
  rw [genus_def, eulerChar_def, anticanonicalVolume_def, Finset.sum_congr rfl fun k _ ↦ hc k]
  push_cast; field_simp [hq_ne]; ring

private lemma lcm_mem_divisibilityFinset {k₁ k₂ : ℕ} (h₁ : k₁ ∈ B.divisibilityFinset)
    (h₂ : k₂ ∈ B.divisibilityFinset) : Nat.lcm k₁ k₂ ∈ B.divisibilityFinset := by
  rw [B.mem_divisibilityFinset_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨hk₁, _, hd₁, t₁, ht₁⟩; rcases h₂ with ⟨hk₂, _, hd₂, t₂, ht₂⟩
  have hL_dvd := Nat.lcm_dvd hd₁ hd₂
  have hL_pos : 0 < k₁.lcm k₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  let g := k₁.gcd k₂; have hg_pos := Nat.gcd_pos_of_pos_left k₂ hk₁
  let d₁ := k₂ / g; let d₂ := k₁ / g
  have hd₁_mul : k₁ * d₁ = k₁.lcm k₂ := by
    rw [← Nat.mul_div_assoc _ (Nat.gcd_dvd_right _ _), ← Nat.gcd_mul_lcm,
      Nat.mul_div_cancel_left _ hg_pos]
  have hd₂_mul : k₂ * d₂ = k₁.lcm k₂ := by
    rw [← Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _), mul_comm k₂, ← Nat.gcd_mul_lcm,
      Nat.mul_div_cancel_left _ hg_pos]
  have hbez := Nat.gcd_eq_gcd_ab d₁ d₂
  rw [(Nat.coprime_div_gcd_div_gcd hg_pos).symm.gcd_eq_one, Nat.cast_one] at hbez
  let u := d₁.gcdA d₂; let v := d₁.gcdB d₂
  refine ⟨hL_pos, Nat.le_of_dvd hB.qQ_pos hL_dvd, hL_dvd, u • t₁ + v • t₂, ?_⟩
  have heq₁ : ((k₁.lcm k₂ : ℤ) * u) • t₁ = ((d₁ : ℤ) * u) • B.M0 := by
    rw [← hd₁_mul, show ((k₁ * d₁ : ℕ) : ℤ) * u = (d₁ : ℤ) * u * k₁ by push_cast; ring,
      mul_smul, natCast_zsmul, ht₁]
  have heq₂ : ((k₁.lcm k₂ : ℤ) * v) • t₂ = ((d₂ : ℤ) * v) • B.M0 := by
    rw [← hd₂_mul, show ((k₂ * d₂ : ℕ) : ℤ) * v = (d₂ : ℤ) * v * k₂ by push_cast; ring,
      mul_smul, natCast_zsmul, ht₂]
  rw [← natCast_zsmul, smul_add, ← mul_smul, ← mul_smul, heq₁, heq₂, ← add_smul, ← hbez, one_smul]

/-- In a Kawamata–Viehweg basket, `B.fanoWeilIndex` belongs to `B.divisibilityFinset`. -/
theorem fanoWeilIndex_mem_divisibilityFinset : B.fanoWeilIndex ∈ B.divisibilityFinset := by
  have hne : B.divisibilityFinset.Nonempty :=
    ⟨1, (B.mem_divisibilityFinset_iff 1).mpr ⟨le_rfl, hB.one_le_qQ, one_dvd _, B.M0, one_nsmul _⟩⟩
  have heq : B.fanoWeilIndex = B.divisibilityFinset.max' hne :=
    le_antisymm (Finset.sup_le fun k hk ↦ Finset.le_max' _ k hk)
      (Finset.le_sup (f := id) (Finset.max'_mem _ hne))
  exact heq ▸ Finset.max'_mem _ hne

/-- Divisibility lattice: $k \in \mathcal{D}(B) \iff 1 \le k \wedge k \mid q_{\mathrm{W}}(B)$. -/
theorem mem_divisibilityFinset_iff (k : ℕ) : k ∈ B.divisibilityFinset ↔ 1 ≤ k ∧ k ∣ B.fanoWeilIndex
    := by
  have hqw := hB.fanoWeilIndex_mem_divisibilityFinset
  rcases (B.mem_divisibilityFinset_iff B.fanoWeilIndex).mp hqw with ⟨hqw1, hqw_le, hqw_dvd, t₀, ht₀⟩
  refine ⟨fun hk ↦ ?_, fun ⟨hk1, hkd⟩ ↦ ?_⟩
  · have hk1 : 1 ≤ k := ((B.mem_divisibilityFinset_iff k).mp hk).1
    have hlcm_le := Finset.le_sup (f := id) (hB.lcm_mem_divisibilityFinset hk hqw)
    have hlcm_pos : 0 < k.lcm B.fanoWeilIndex :=
      Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    have hlcm_eq : k.lcm B.fanoWeilIndex = B.fanoWeilIndex :=
      le_antisymm hlcm_le (Nat.le_of_dvd hlcm_pos (Nat.dvd_lcm_right k _))
    exact ⟨hk1, hlcm_eq ▸ Nat.dvd_lcm_left k B.fanoWeilIndex⟩
  · have ⟨c, hc⟩ := hkd
    refine (B.mem_divisibilityFinset_iff k).mpr
      ⟨hk1, le_trans (Nat.le_of_dvd hqw1 hkd) hqw_le, dvd_trans hkd hqw_dvd, c • t₀, ?_⟩
    rw [← mul_nsmul, mul_comm, ← hc, ht₀]

private lemma fanoWeilIndex_spec : 1 ≤ B.fanoWeilIndex ∧ B.fanoWeilIndex ≤ B.qQ ∧
    B.fanoWeilIndex ∣ B.qQ ∧ ∃ t : T, B.fanoWeilIndex • t = B.M0 :=
  (B.mem_divisibilityFinset_iff _).mp hB.fanoWeilIndex_mem_divisibilityFinset

/-- The Fano–Weil index satisfies $1 \le q_{\mathrm{W}}(B)$. -/
theorem one_le_fanoWeilIndex : 1 ≤ B.fanoWeilIndex := hB.fanoWeilIndex_spec.1

/-- The Fano–Weil index $q_{\mathrm{W}}(B)$ is strictly positive. -/
lemma fanoWeilIndex_pos : 0 < B.fanoWeilIndex := hB.one_le_fanoWeilIndex

/-- The Fano–Weil index satisfies $q_{\mathrm{W}}(B) \le q_{\mathbb{Q}}$. -/
theorem fanoWeilIndex_le_qQ : B.fanoWeilIndex ≤ B.qQ := hB.fanoWeilIndex_spec.2.1

/-- The Fano–Weil index divides $q_{\mathbb{Q}}$. -/
theorem fanoWeilIndex_dvd_qQ : B.fanoWeilIndex ∣ B.qQ := hB.fanoWeilIndex_spec.2.2.1

/-- Witness torsion class solving $q_{\mathrm{W}}(B) \cdot t = M_0$. -/
theorem exists_fanoWeilIndex_nsmul_eq_M0 : ∃ t : T, B.fanoWeilIndex • t = B.M0 :=
  hB.fanoWeilIndex_spec.2.2.2

/-- If no divisor $k \ge 2$ of $q_{\mathbb{Q}}$ divides $M_0$ in $T$, then $q_{\mathrm{W}}(B) = 1$.
-/
lemma fanoWeilIndex_eq_one_of_forall_nsmul_ne_M0 (hno : ∀ k : ℕ, 2 ≤ k → k ∣ B.qQ → ∀ t : T, k • t ≠
    B.M0) : B.fanoWeilIndex = 1 := by
  have h1 := hB.one_le_fanoWeilIndex; by_contra hne
  obtain ⟨t, ht⟩ := hB.exists_fanoWeilIndex_nsmul_eq_M0
  exact hno B.fanoWeilIndex (by omega) hB.fanoWeilIndex_dvd_qQ t ht

/-- Injectivity of combined restriction $T \hookrightarrow \prod_k \mathbb{Z}/r_k\mathbb{Z}$. -/
theorem combinedRestriction_injective : Function.Injective B.combinedRestriction := by
  rw [injective_iff_map_eq_zero]; intro t ht; by_contra hne
  have hsupp : B.nonCartierSupport t = ∅ := by
    ext k; have hk : B.ρ k t = 0 := congrFun ht k; simp [hk]
  have hchi := B.eulerChar_zero_left t
  rw [hsupp, Finset.sum_empty, add_zero, hB.eulerChar_zero_of_ne_zero hne] at hchi; norm_num at hchi

/-- **Finiteness of torsion** for any group $T$ carrying a Kawamata–Viehweg basket. -/
theorem finite_torsion : Finite T := by
  have (k : Fin B.s) : NeZero (B.basket k).r := ⟨(hB.r_pos k).ne'⟩
  exact Finite.of_injective B.combinedRestriction hB.combinedRestriction_injective

/-- For any Kawamata–Viehweg basket, the range of `B.h0RR n` is bounded above. -/
lemma bddAbove_range_h0RR (n : ℤ) : BddAbove (Set.range fun t : T ↦ B.h0RR n t) := by
  have := hB.finite_torsion; exact B.bddAbove_range_h0RR n

/-- For any Kawamata–Viehweg basket, every twisted section count `B.h0RR n t` is at most `B.pn n`.
-/
lemma h0RR_le_pn (n : ℤ) (t : T) : B.h0RR n t ≤ B.pn n := le_csSup (hB.bddAbove_range_h0RR n) ⟨t,
  rfl⟩

/-- The cardinality $|T|$ divides $\prod_{k=0}^{s-1} r_k$. -/
theorem card_dvd_prod_r : Nat.card T ∣ ∏ k : Fin B.s, (B.basket k).r := by
  have (k : Fin B.s) : NeZero (B.basket k).r := ⟨(hB.r_pos k).ne'⟩
  have heq : Nat.card T = Nat.card B.combinedRestriction.range :=
    Nat.card_congr (Equiv.ofInjective B.combinedRestriction hB.combinedRestriction_injective)
  have hdvd : Nat.card B.combinedRestriction.range ∣ Nat.card (∀ k, ZMod (B.basket k).r) :=
    ⟨B.combinedRestriction.range.index,
      B.combinedRestriction.range.index_mul_card.symm.trans (mul_comm _ _)⟩
  rwa [← heq, Nat.card_pi, Finset.prod_congr rfl fun _ _ ↦
    Nat.card_eq_fintype_card.trans (ZMod.card _)] at hdvd

/-- In a Kawamata–Viehweg basket, `1 ≤ B.gorensteinIndex`. -/
lemma one_le_gorensteinIndex : 1 ≤ B.gorensteinIndex := by
  rw [Nat.one_le_iff_ne_zero, gorensteinIndex_def]; intro h0; rw [Finset.lcm_eq_zero_iff] at h0
  rcases h0 with ⟨k, _, hk0⟩; exact (hB.r_pos k).ne' hk0

/-- In a Kawamata–Viehweg basket, `B.gorensteinIndex` is strictly positive. -/
lemma gorensteinIndex_pos : 0 < B.gorensteinIndex := hB.one_le_gorensteinIndex

/-- The global Gorenstein index $r(B)$ annihilates every torsion element $t \in T$. -/
theorem gorensteinIndex_nsmul_eq_zero (t : T) : B.gorensteinIndex • t = 0 := by
  refine hB.combinedRestriction_injective ?_; ext k; obtain ⟨c, hc⟩ := B.dvd_gorensteinIndex k
  simp only [map_zero, combinedRestriction_apply]
  rw [map_nsmul, hc, mul_comm, mul_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

/-- The additive order of every $t \in T$ divides $r(B)$. -/
theorem addOrderOf_dvd_gorensteinIndex (t : T) : addOrderOf t ∣ B.gorensteinIndex :=
  addOrderOf_dvd_of_nsmul_eq_zero (hB.gorensteinIndex_nsmul_eq_zero t)

/-- When $s = 0$ (empty basket), $T$ is a subsingleton. -/
theorem subsingleton_of_s_eq_zero (hs : B.s = 0) : Subsingleton T := by
  have : IsEmpty (Fin B.s) := hs ▸ Fin.isEmpty
  exact Function.Injective.subsingleton hB.combinedRestriction_injective

/-- When $s = 0$, $|T| = 1$. -/
theorem card_eq_one_of_s_eq_zero (hs : B.s = 0) : Nat.card T = 1 := by
  have := hB.subsingleton_of_s_eq_zero hs; exact Nat.card_unique

/-- When $s = 0$, $q_{\mathrm{W}}(B) = q_{\mathbb{Q}}$. -/
theorem fanoWeilIndex_eq_qQ_of_s_eq_zero (hs : B.s = 0) : B.fanoWeilIndex = B.qQ := by
  have := hB.subsingleton_of_s_eq_zero hs; exact B.fanoWeilIndex_eq_qQ_of_subsingleton hB.one_le_qQ

/-- **Gorenstein Fano index bound**: when $s = 0$, $q_{\mathbb{Q}} \le 4$. -/
theorem qQ_le_four_of_s_eq_zero (hs : B.s = 0) : B.qQ ≤ 4 := by
  by_contra hgt; have : IsEmpty (Fin B.s) := hs ▸ Fin.isEmpty
  have hq : (5 : ℚ) ≤ B.qQ := by exact_mod_cast (show 5 ≤ B.qQ by omega)
  have hq_ne : (B.qQ : ℚ) ≠ 0 := by linarith
  have h1 := hB.eulerChar_neg_of_lt_qQ (n := 1) le_rfl (by omega) 0
  have h2 := hB.eulerChar_neg_of_lt_qQ (n := 2) (by decide) (by omega) 0
  rw [eulerChar_def, B.c2Pairing_of_s_eq_zero hs, Fintype.sum_empty, add_zero] at h1 h2
  push_cast at h1 h2; field_simp [hq_ne] at h1 h2
  have hc : 12 * ((B.qQ : ℚ) - 4) * ((B.qQ : ℚ) - 3) = 0 := by
    have c1 := congrArg (fun x ↦ 2 * ((B.qQ : ℚ) - 4) * x) h1
    have c2 := congrArg (fun x ↦ ((B.qQ : ℚ) - 1) * x) h2; linarith
  nlinarith

private lemma forall_coprime_r_of_fanoWeilIndex_eq_qQ (heq : B.fanoWeilIndex = B.qQ) (k : Fin B.s) :
    Nat.Coprime B.qQ (B.basket k).r := by
  obtain ⟨t, ht⟩ := heq ▸ hB.exists_fanoWeilIndex_nsmul_eq_M0; have hr := hB.r_pos k
  have hlift : (B.localLift k B.M0 : ℤ) ≡ B.qQ * B.localLift k t [ZMOD (B.basket k).r] := by
    have : NeZero (B.basket k).r := ⟨hr.ne'⟩
    refine (ZMod.intCast_eq_intCast_iff _ _ (B.basket k).r).mp ?_; push_cast
    rw [B.natCast_localLift_eq_ρ hr, B.natCast_localLift_eq_ρ hr, ← ht, map_nsmul, nsmul_eq_mul]
  obtain ⟨v, hv⟩ := Int.modEq_iff_dvd.mp ((hB.kawamata_modEq k).trans hlift).symm
  have hd₁ := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left B.qQ (B.basket k).r)
  have hd₂ := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right B.qQ (B.basket k).r)
  have hgd : ((B.qQ.gcd (B.basket k).r : ℕ) : ℤ) ∣ 1 := by
    rw [show (1 : ℤ) = B.qQ * (B.localLift k t - B.a k) + (B.basket k).r * v by linarith]
    exact dvd_add (hd₁.mul_right _) (hd₂.mul_right _)
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hgd)

private lemma fanoWeilIndex_eq_qQ_of_coprime_addOrderOf_M0 (hcop : Nat.Coprime B.qQ (addOrderOf
    B.M0)) : B.fanoWeilIndex = B.qQ := by
  let d := addOrderOf B.M0
  have hbez := Nat.gcd_eq_gcd_ab B.qQ d; rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  have hmem : B.qQ ∈ B.divisibilityFinset := by
    refine (B.mem_divisibilityFinset_iff B.qQ).mpr
      ⟨hB.one_le_qQ, le_rfl, dvd_rfl, B.qQ.gcdA d • B.M0, ?_⟩
    have hsp : (B.qQ : ℤ) * B.qQ.gcdA d = 1 - B.qQ.gcdB d * (d : ℤ) := by linarith
    rw [← natCast_zsmul, ← mul_smul, hsp, sub_smul, one_smul, mul_smul, natCast_zsmul,
      addOrderOf_nsmul_eq_zero, smul_zero, sub_zero]
  exact le_antisymm hB.fanoWeilIndex_le_qQ (Finset.le_sup (f := id) hmem)

/-- **Four-way coprimality equivalence (`List.TFAE`)** for $q_{\mathrm{W}}(B) = q_{\mathbb{Q}}$. -/
theorem fanoWeilIndex_eq_qQ_tfae : List.TFAE [B.fanoWeilIndex = B.qQ, Nat.Coprime B.qQ
    B.gorensteinIndex, ∀ k : Fin B.s, Nat.Coprime B.qQ (B.basket k).r, Nat.Coprime B.qQ (addOrderOf
    B.M0)] := by
  tfae_have 1 → 3 := hB.forall_coprime_r_of_fanoWeilIndex_eq_qQ
  tfae_have 3 → 2 := coprime_gorensteinIndex_iff_forall_coprime_r.mpr
  tfae_have 2 → 4 := fun h ↦ h.coprime_dvd_right (hB.addOrderOf_dvd_gorensteinIndex B.M0)
  tfae_have 4 → 1 := hB.fanoWeilIndex_eq_qQ_of_coprime_addOrderOf_M0
  tfae_finish

/-- $q_{\mathrm{W}}(B) = q_{\mathbb{Q}}$ iff $q_{\mathbb{Q}}$ is coprime to `B.gorensteinIndex`.
-/
theorem fanoWeilIndex_eq_qQ_iff_coprime_gorensteinIndex :
    B.fanoWeilIndex = B.qQ ↔ B.qQ.Coprime B.gorensteinIndex := hB.fanoWeilIndex_eq_qQ_tfae.out 1 2

/-- $q_{\mathrm{W}}(B) = q_{\mathbb{Q}}$ iff $q_{\mathbb{Q}}$ is coprime to every local index
`r_k`. -/
theorem fanoWeilIndex_eq_qQ_iff_forall_coprime_r :
    B.fanoWeilIndex = B.qQ ↔ ∀ k, B.qQ.Coprime (B.basket k).r := hB.fanoWeilIndex_eq_qQ_tfae.out 1 3

/-- $q_{\mathrm{W}}(B) = q_{\mathbb{Q}}$ iff $q_{\mathbb{Q}}$ is coprime to `addOrderOf B.M0`. -/
theorem fanoWeilIndex_eq_qQ_iff_coprime_addOrderOf_M0 :
    B.fanoWeilIndex = B.qQ ↔ B.qQ.Coprime (addOrderOf B.M0) := hB.fanoWeilIndex_eq_qQ_tfae.out 1 4

/-- Whenever $q_{\mathrm{W}}(B) = q_{\mathbb{Q}}$, $q_{\mathbb{Q}}$ is coprime to $|T|$. -/
theorem coprime_qQ_card_of_fanoWeilIndex_eq_qQ (heq : B.fanoWeilIndex = B.qQ) : Nat.Coprime B.qQ
  (Nat.card T) := (Nat.Coprime.prod_right fun k _ ↦ (hB.fanoWeilIndex_eq_qQ_iff_forall_coprime_r.mp
  heq) k) |>.coprime_dvd_right hB.card_dvd_prod_r

/-- Every $t \in T$ of prime additive order has non-empty support $S_t \neq \emptyset$. -/
theorem nonCartierSupport_nonempty_of_prime {t : T} (hp : Nat.Prime (addOrderOf t)) :
    (B.nonCartierSupport t).Nonempty := by
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have ht0 : t = 0 := hB.combinedRestriction_injective (by
    ext k; have hk : k ∉ B.nonCartierSupport t := by simp [hemp]
    simpa using hk)
  subst ht0; exact hp.ne_one addOrderOf_zero

/-- Local lift factorization at a prime-order torsion element $t \in T$ ($\mathrm{ord}(t) = p$). -/
theorem exists_localLift_eq_mul_div_of_prime {t : T} (hp : Nat.Prime (addOrderOf t)) {k : Fin B.s}
    (hk : k ∈ B.nonCartierSupport t) : ∃ v ∈ Finset.Ico 1 (addOrderOf t), Nat.Coprime (addOrderOf t)
    v ∧ B.localLift k t = v * ((B.basket k).r / addOrderOf t) ∧ ∀ u : ℕ, B.localLift k (u • t) = ((u
    * v) % addOrderOf t) * ((B.basket k).r / addOrderOf t) := by
  have hr_pos := hB.r_pos k
  have hr_eq := (Nat.mul_div_cancel' (dvd_r_of_mem_nonCartierSupport_of_prime hp hk)).symm
  have hz : (addOrderOf t * B.localLift k t) % (B.basket k).r = 0 := by
    rw [← B.localLift_nsmul_of_r_pos hr_pos, addOrderOf_nsmul_eq_zero, localLift_zero]
  generalize hm : (B.basket k).r / addOrderOf t = m at hr_eq ⊢
  let v := B.localLift k t / m
  have hm_dvd := (Nat.mul_dvd_mul_iff_left hp.pos).mp (hr_eq ▸ Nat.dvd_of_mod_eq_zero hz)
  have hv_mul : B.localLift k t = v * m := (Nat.div_mul_cancel hm_dvd).symm
  have hv_lt : v < addOrderOf t :=
    Nat.lt_of_mul_lt_mul_right (by have hlt := B.localLift_lt hr_pos t; rwa [hv_mul, hr_eq] at hlt)
  have hv_pos : 1 ≤ v := by
    rcases eq_zero_or_pos v with hv0 | hvp
    · exfalso; have hlift0 : B.localLift k t = 0 := by rw [hv_mul, hv0, zero_mul]
      exact (B.mem_nonCartierSupport_iff t k).mp hk ((B.localLift_eq_zero_iff hr_pos t).mp hlift0)
    · exact hvp
  have hcop : Nat.Coprime (addOrderOf t) v :=
    hp.coprime_iff_not_dvd.mpr fun hdvd ↦ Nat.not_lt.mpr (Nat.le_of_dvd hv_pos hdvd) hv_lt
  refine ⟨v, Finset.mem_Ico.mpr ⟨hv_pos, hv_lt⟩, hcop, hv_mul, fun u ↦ ?_⟩
  rw [B.localLift_nsmul_of_r_pos hr_pos, hv_mul, hr_eq, show u * (v * m) = m * (u * v) by ring,
    show addOrderOf t * m = m * addOrderOf t by ring, Nat.mul_mod_mul_left, mul_comm]

/-- **Prime-order torsion-sum formula**: $(p + 1)\sum_{k \in S_t} r_k = 24 p$. -/
theorem prime_torsion_sum {t : T} (hp : Nat.Prime (addOrderOf t)) : (addOrderOf t + 1) * ∑ k ∈
    B.nonCartierSupport t, (B.basket k).r = 24 * addOrderOf t := by
  let p := addOrderOf t
  have hp_ne : (p : ℚ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have hp1_ne : (p : ℚ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  have hchi_u : ∀ u ∈ Finset.Ico 1 p, 1 + ∑ k ∈ B.nonCartierSupport t,
      (B.basket k).weilCorrection (B.localLift k (u • t) : ℤ) = 0 := fun u hu ↦ by
    rw [Finset.mem_Ico] at hu; have h0 := hB.eulerChar_zero_of_ne_zero fun h0 ↦
      Nat.not_lt.mpr (Nat.le_of_dvd hu.1 (addOrderOf_dvd_of_nsmul_eq_zero h0)) hu.2
    rw [B.eulerChar_zero_left] at h0
    rwa [Finset.sum_subset (B.nonCartierSupport_nsmul_subset u t) fun k _ hknot ↦ by
      rw [B.localLift_eq_zero_of_not_mem_nonCartierSupport hknot, Nat.cast_zero,
        ReidBasketPoint.weilCorrection_zero]] at h0
  have hinner : ∀ k ∈ B.nonCartierSupport t,
      ∑ u ∈ Finset.Ico 1 p, (B.basket k).weilCorrection (B.localLift k (u • t) : ℤ) =
        -((B.basket k).r : ℚ) * ((p : ℚ) ^ 2 - 1) / (24 * (p : ℚ)) := fun k hk ↦ by
    obtain ⟨v, _, hcop, _, hlift_u⟩ := hB.exists_localLift_eq_mul_div_of_prime hp hk
    have hr_eq : (B.basket k).r = p * ((B.basket k).r / p) :=
      (Nat.mul_div_cancel' (dvd_r_of_mem_nonCartierSupport_of_prime hp hk)).symm
    have hm1 : 1 ≤ (B.basket k).r / p := by
      have hr0 := hB.r_pos k; rcases eq_zero_or_pos ((B.basket k).r / p) with h0 | hpos
      · rw [h0, mul_zero] at hr_eq; omega
      · exact hpos
    let f : ℕ → ℕ := fun u ↦ (u * v) % p
    have hinj : Set.InjOn f (Finset.Ico 1 p) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
      rw [Finset.mem_coe, Finset.mem_Ico] at hu₁ hu₂
      have hmod : u₁ ≡ u₂ [MOD p] := Nat.ModEq.cancel_right_of_coprime hcop heq
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hu₁.2, Nat.mod_eq_of_lt hu₂.2] at hmod
    have himg : (Finset.Ico 1 p).image f = Finset.Ico 1 p := Finset.eq_of_subset_of_card_le
      (fun w hw ↦ by
        rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩; rw [Finset.mem_Ico] at hu ⊢
        refine ⟨Nat.pos_of_ne_zero fun h0 ↦ Nat.not_lt.mpr (Nat.le_of_dvd hu.1
          (hcop.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h0))) hu.2, Nat.mod_lt _ hp.pos⟩)
      (by rw [Finset.card_image_of_injOn hinj])
    have hperm : ∑ u ∈ Finset.Ico 1 p, (B.basket k).weilCorrection (B.localLift k (u • t) : ℤ) =
        ∑ w ∈ Finset.Ico 1 p, (B.basket k).weilCorrection ((w * ((B.basket k).r / p) : ℕ) : ℤ) := by
      conv_rhs => rw [← himg, Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [hlift_u u]
    rw [hperm]; exact (hB.isWellFormed_basket k).sum_weilCorrection_torsion hp.two_le hm1 hr_eq
  have htot := Finset.sum_eq_zero hchi_u
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub
    hp.one_le, Nat.cast_one, Finset.sum_comm, Finset.sum_congr rfl hinner] at htot
  rw [show ∑ k ∈ B.nonCartierSupport t, -((B.basket k).r : ℚ) * ((p : ℚ) ^ 2 - 1) / (24 * p) =
      -(((p : ℚ) ^ 2 - 1) / (24 * p)) * ∑ k ∈ B.nonCartierSupport t, ((B.basket k).r : ℚ) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring] at htot
  have hrat : ((p : ℚ) + 1) * ∑ k ∈ B.nonCartierSupport t, ((B.basket k).r : ℚ) = 24 * (p : ℚ) := by
    have hclear := congrArg (24 * (p : ℚ) * ·) htot
    rw [mul_add, mul_zero, show 24 * (p : ℚ) * (-(((p : ℚ) ^ 2 - 1) / (24 * (p : ℚ))) *
        ∑ k ∈ B.nonCartierSupport t, ((B.basket k).r : ℚ)) =
        -((p : ℚ) ^ 2 - 1) * ∑ k ∈ B.nonCartierSupport t, ((B.basket k).r : ℚ) by
      field_simp [hp_ne]] at hclear
    exact mul_left_cancel₀ hp1_ne (by linarith)
  exact_mod_cast hrat

/-- For every $t \in T$ of prime additive order $p$, $(p + 1) \mid 24$. -/
theorem add_one_dvd_twenty_four_of_prime {t : T} (hp : Nat.Prime (addOrderOf t)) : (addOrderOf t +
    1) ∣ 24 :=
  (show Nat.Coprime (addOrderOf t + 1) (addOrderOf t) by simp).dvd_of_dvd_mul_left
    ⟨∑ k ∈ B.nonCartierSupport t, (B.basket k).r,
      (mul_comm 24 (addOrderOf t)).symm.trans (hB.prime_torsion_sum hp).symm⟩
end KawamataViehwegConsequences
end OrbifoldFanoBasket.IsKawamataViehweg
end TorsionFinitenessAndIndices
section SchemeWeilPolarizations
local notation "WeilCl[" K ", " X "]" =>
  TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.ClassGroup
    (@TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.ofScheme X inferInstance
      (Scheme.IsThreefoldOver.isNoetherian K))
/-- A scheme-theoretic Weil divisor class polarization $(B, [A_X], [K_X], \iota)$ on $X$. -/
@[ext]
structure WeilFanoPolarization (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [X.IsProjectiveThreefoldOver K] (T : Type v) [AddCommGroup T] where
  /-- Underlying orbifold $\mathbb{Q}$-Fano basket over $T$. -/
  basket : OrbifoldFanoBasket T
  /-- Fundamental $\mathbb{Q}$-Cartier Weil divisor class $[A_X] \in \mathrm{Cl}(X)$. -/
  ampleClass : WeilCl[K, X]
  /-- Canonical Weil divisor class $[K_X] \in \mathrm{Cl}(X)$. -/
  canonicalClass : WeilCl[K, X]
  /-- Torsion subgroup homomorphism $\iota : T \to \mathrm{Cl}(X)$. -/
  torsionHom : T →+ WeilCl[K, X]

/-- Every projective threefold $X$ over $K$ admits at least two distinct `WeilFanoPolarization`s. -/
instance instNontrivialWeilFanoPolarization (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [X.IsProjectiveThreefoldOver K] (T : Type v) [AddCommGroup T] :
    Nontrivial (WeilFanoPolarization K X T) :=
  ⟨⟨⟨1, 1, 0, Fin.elim0, 0, Fin.elim0, fun k ↦ k.elim0⟩, 0, 0, 0⟩,
    ⟨⟨2, 1, 0, Fin.elim0, 0, Fin.elim0, fun k ↦ k.elim0⟩, 0, 0, 0⟩,
    fun h ↦ by have h' : (1 : ℕ) = 2 := congrArg (fun P ↦ P.basket.qQ) h; omega⟩
namespace WeilFanoPolarization
section ExplicitPolarization
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
  [X.IsProjectiveThreefoldOver K] {T : Type v} [AddCommGroup T] (P : WeilFanoPolarization K X T)
/-- Polarization: `IsKawamataViehweg`, injective $\iota$, $[K_X]+q_{\mathbb{Q}}[A_X]=\iota(M_0)$. -/
def IsPolarized : Prop := P.basket.IsKawamataViehweg ∧ Function.Injective P.torsionHom ∧
  P.canonicalClass + (P.basket.qQ : ℤ) • P.ampleClass = P.torsionHom P.basket.M0

/-- Definitional characterization of `WeilFanoPolarization.IsPolarized`. -/
@[grind =] lemma isPolarized_iff : P.IsPolarized ↔ P.basket.IsKawamataViehweg ∧
  Function.Injective P.torsionHom ∧ P.canonicalClass + (P.basket.qQ : ℤ) • P.ampleClass =
  P.torsionHom P.basket.M0 := Iff.rfl
end ExplicitPolarization
section PolarizedConsequences
variable {K : Type u} [Field K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
  [X.IsProjectiveThreefoldOver K] {T : Type v} [AddCommGroup T]
section ImplicitP
variable {P : WeilFanoPolarization K X T} (hP : P.IsPolarized)
include hP
/-- The underlying orbifold basket of a polarized `WeilFanoPolarization` is Kawamata–Viehweg. -/
lemma IsPolarized.isKawamataViehweg : P.basket.IsKawamataViehweg := hP.1

/-- The torsion homomorphism `P.torsionHom` of a polarized threefold is injective. -/
lemma IsPolarized.torsionHom_injective : Function.Injective P.torsionHom := hP.2.1

/-- Fundamental linear equivalence relation $[K_X] + q_{\mathbb{Q}}[A_X] = \iota(M_0)$. -/
lemma IsPolarized.canonicalClass_add_qQ_smul : P.canonicalClass + (P.basket.qQ : ℤ) • P.ampleClass =
  P.torsionHom P.basket.M0 := hP.2.2

/-- The Gorenstein index $r(B)$ annihilates $\iota(t)$ in $\mathrm{Cl}(X)$. -/
theorem IsPolarized.gorensteinIndex_nsmul_torsionHom_eq_zero (t : T) : P.basket.gorensteinIndex •
    P.torsionHom t = 0 := by
  rw [← map_nsmul, hP.isKawamataViehweg.gorensteinIndex_nsmul_eq_zero, map_zero]

/-- Every image class $\iota(t)$ lies in $\mathrm{Cl}(X)_{\mathrm{tors}}$. -/
theorem IsPolarized.torsionHom_mem_torsion (t : T) : P.torsionHom t ∈ AddCommGroup.torsion
    (WeilCl[K, X]) := by
  rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
  exact ⟨P.basket.gorensteinIndex, hP.isKawamataViehweg.gorensteinIndex_pos,
    hP.gorensteinIndex_nsmul_torsionHom_eq_zero t⟩

/-- Explicit decomposition witnessing $q_{\mathrm{W}}(B)$-divisibility of $-[K_X]$ in
$\mathbb{Z}[A_X] + \iota(T)$. -/
lemma IsPolarized.exists_fanoWeilIndex_zsmul_ample_add_torsion : ∃ (m : ℤ) (t : T),
    (P.basket.fanoWeilIndex : ℤ) • (m • P.ampleClass + P.torsionHom t) = -P.canonicalClass := by
  obtain ⟨t₀, ht₀⟩ := hP.isKawamataViehweg.exists_fanoWeilIndex_nsmul_eq_M0
  refine ⟨(P.basket.qQ / P.basket.fanoWeilIndex : ℕ), -t₀, ?_⟩
  rw [zsmul_add, ← mul_zsmul, ← Nat.cast_mul, Nat.mul_div_cancel'
    hP.isKawamataViehweg.fanoWeilIndex_dvd_qQ, map_neg, zsmul_neg, ← map_zsmul, natCast_zsmul t₀,
    ht₀, ← hP.canonicalClass_add_qQ_smul]; abel

/-- The anticanonical class $-[K_X]$ is $q_{\mathrm{W}}(B)$-divisible in $\mathrm{Cl}(X)$. -/
theorem IsPolarized.exists_fanoWeilIndex_zsmul_eq_neg_canonical :
    ∃ D : WeilCl[K, X], (P.basket.fanoWeilIndex : ℤ) • D = -P.canonicalClass :=
  let ⟨m, t, h⟩ := hP.exists_fanoWeilIndex_zsmul_ample_add_torsion
  ⟨m • P.ampleClass + P.torsionHom t, h⟩

/-- Anticanonical divisibility criterion when $[A_X]$ is torsion-free mod $\iota(T)$. -/
theorem IsPolarized.exists_zsmul_eq_neg_canonicalClass_iff (htf : ∀ (m : ℤ) (t : T), m •
    P.ampleClass + P.torsionHom t = 0 → m = 0) {k : ℕ} (hk : 1 ≤ k) : (∃ (m : ℤ) (t : T), (k : ℤ) •
    (m • P.ampleClass + P.torsionHom t) = -P.canonicalClass) ↔ k ∣ P.basket.fanoWeilIndex := by
  refine ⟨fun ⟨m, t, hmt⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · have hrel : ((k : ℤ) * m - (P.basket.qQ : ℤ)) • P.ampleClass +
        P.torsionHom (k • t + P.basket.M0) = 0 := by
      have hneg : -P.canonicalClass = (P.basket.qQ : ℤ) • P.ampleClass - P.torsionHom P.basket.M0 :=
        by
        rw [← hP.canonicalClass_add_qQ_smul]; abel
      rw [zsmul_add, ← mul_zsmul, natCast_zsmul, ← map_nsmul, hneg] at hmt
      rw [sub_zsmul, map_add]; have hsub := sub_eq_zero.mpr hmt; abel_nf at hsub ⊢; exact hsub
    have hm_eq : (k : ℤ) * m = P.basket.qQ := sub_eq_zero.mp (htf _ _ hrel)
    have hm_pos : 0 < m := pos_of_mul_pos_right
      (hm_eq ▸ Nat.cast_pos.mpr hP.isKawamataViehweg.qQ_pos) (by positivity)
    have hkd_qQ : k ∣ P.basket.qQ := ⟨m.toNat, by
      exact_mod_cast (Int.toNat_of_nonneg hm_pos.le ▸ hm_eq.symm : (P.basket.qQ : ℤ) = k * m.toNat)⟩
    rw [hm_eq, sub_self, zero_zsmul, zero_add] at hrel
    have h0 := hP.torsionHom_injective (hrel.trans P.torsionHom.map_zero.symm)
    have hkt : k • (-t) = P.basket.M0 := by
      rw [← natCast_zsmul, zsmul_neg, natCast_zsmul, eq_neg_of_add_eq_zero_left h0, neg_neg]
    exact ((hP.isKawamataViehweg.mem_divisibilityFinset_iff k).mp
      ((P.basket.mem_divisibilityFinset_iff k).mpr
        ⟨hk, Nat.le_of_dvd hP.isKawamataViehweg.qQ_pos hkd_qQ, hkd_qQ, -t, hkt⟩)).2
  · obtain ⟨m₀, t₀, hmt₀⟩ := hP.exists_fanoWeilIndex_zsmul_ample_add_torsion
    refine ⟨(c : ℤ) * m₀, c • t₀, ?_⟩
    rw [← hmt₀, hc, Nat.cast_mul, mul_zsmul, zsmul_add, mul_zsmul, ← natCast_zsmul t₀, map_zsmul,
      zsmul_add, zsmul_add]

/-- $-[K_X]$ is $q_{\mathbb{Q}}$-divisible in $\mathbb{Z}[A_X] + \iota(T)$ iff
$q_{\mathrm{W}}(B) = q_{\mathbb{Q}}$. -/
theorem IsPolarized.exists_qQ_zsmul_eq_neg_canonicalClass_iff (htf : ∀ (m : ℤ) (t : T), m •
    P.ampleClass + P.torsionHom t = 0 → m = 0) : (∃ (m : ℤ) (t : T), (P.basket.qQ : ℤ) • (m •
    P.ampleClass + P.torsionHom t) = -P.canonicalClass) ↔ P.basket.fanoWeilIndex = P.basket.qQ := by
  rw [hP.exists_zsmul_eq_neg_canonicalClass_iff htf hP.isKawamataViehweg.one_le_qQ]
  exact ⟨fun hdvd ↦ Nat.dvd_antisymm hP.isKawamataViehweg.fanoWeilIndex_dvd_qQ hdvd,
    fun heq ↦ heq ▸ dvd_rfl⟩

/-- $q_{\mathrm{W}}(B) = q_{\mathbb{Q}}$ iff $q_{\mathbb{Q}}$ is coprime to the additive order
of $[K_X] + q_{\mathbb{Q}}[A_X]$ in $\mathrm{Cl}(X)$. -/
theorem IsPolarized.fanoWeilIndex_eq_qQ_iff_coprime_addOrderOf_canonical : P.basket.fanoWeilIndex =
    P.basket.qQ ↔ P.basket.qQ.Coprime (addOrderOf (P.canonicalClass + (P.basket.qQ : ℤ) •
    P.ampleClass)) := by
  rw [hP.canonicalClass_add_qQ_smul, addOrderOf_injective P.torsionHom hP.torsionHom_injective]
  exact hP.isKawamataViehweg.fanoWeilIndex_eq_qQ_iff_coprime_addOrderOf_M0

/-- Five-way `List.TFAE` for $q_{\mathbb{Q}}$-divisibility of $-[K_X]$ in
$\mathbb{Z}[A_X] + \iota(T)$. -/
theorem IsPolarized.anticanonical_qQ_divisible_tfae (htf : ∀ (m : ℤ) (t : T), m • P.ampleClass +
    P.torsionHom t = 0 → m = 0) : List.TFAE [∃ (m : ℤ) (t : T), (P.basket.qQ : ℤ) • (m •
    P.ampleClass + P.torsionHom t) = -P.canonicalClass, P.basket.fanoWeilIndex = P.basket.qQ,
    Nat.Coprime P.basket.qQ P.basket.gorensteinIndex, ∀ k : Fin P.basket.s, Nat.Coprime P.basket.qQ
    (P.basket.basket k).r, P.basket.qQ.Coprime (addOrderOf (P.canonicalClass + (P.basket.qQ : ℤ) •
    P.ampleClass))] := by
  tfae_have 1 ↔ 2 := hP.exists_qQ_zsmul_eq_neg_canonicalClass_iff htf
  tfae_have 2 ↔ 3 := hP.isKawamataViehweg.fanoWeilIndex_eq_qQ_iff_coprime_gorensteinIndex
  tfae_have 3 ↔ 4 :=
    OrbifoldFanoBasket.IsKawamataViehweg.coprime_gorensteinIndex_iff_forall_coprime_r
  tfae_have 2 ↔ 5 := hP.fanoWeilIndex_eq_qQ_iff_coprime_addOrderOf_canonical
  tfae_finish
end ImplicitP
section ExplicitP
variable (P : WeilFanoPolarization K X T) (hP : P.IsPolarized)
include hP
/-- Induced additive homomorphism $T \to \mathrm{Cl}(X)_{\mathrm{tors}}$. -/
noncomputable def torsionToClassTorsionHom : T →+ AddCommGroup.torsion (WeilCl[K, X]) :=
  P.torsionHom.codRestrict (AddCommGroup.torsion _) hP.torsionHom_mem_torsion

/-- Coercing `P.torsionToClassTorsionHom hP t` back to `Cl(X)` recovers `P.torsionHom t`. -/
@[simp, grind =] lemma coe_torsionToClassTorsionHom_apply (t : T) :
  (P.torsionToClassTorsionHom hP t : WeilCl[K, X]) = P.torsionHom t := rfl

/-- The restricted homomorphism $T \to \mathrm{Cl}(X)_{\mathrm{tors}}$ is injective. -/
theorem torsionToClassTorsionHom_injective : Function.Injective (P.torsionToClassTorsionHom hP) :=
  (Subtype.val_injective.of_comp_iff (P.torsionToClassTorsionHom hP)).mp hP.torsionHom_injective

/-- Additive isomorphism $T \simeq_+ \mathrm{Cl}(X)_{\mathrm{tors}}$ when surjective on torsion. -/
noncomputable def torsionEquivClassTorsion
    (hsurj : ∀ c ∈ AddCommGroup.torsion (WeilCl[K, X]), c ∈ P.torsionHom.range) :
    T ≃+ AddCommGroup.torsion (WeilCl[K, X]) :=
  AddEquiv.ofBijective (P.torsionToClassTorsionHom hP) ⟨P.torsionToClassTorsionHom_injective hP,
    fun ⟨c, hc⟩ ↦ by obtain ⟨t, rfl⟩ := hsurj c hc; exact ⟨t, rfl⟩⟩

/-- Coercing `P.torsionEquivClassTorsion hP hsurj t` back to `Cl(X)` recovers `P.torsionHom t`. -/
@[simp, grind =] lemma coe_torsionEquivClassTorsion_apply
    (hsurj : ∀ c ∈ AddCommGroup.torsion (WeilCl[K, X]), c ∈ P.torsionHom.range) (t : T) :
  (P.torsionEquivClassTorsion hP hsurj t : WeilCl[K, X]) = P.torsionHom t := rfl
end ExplicitP
end PolarizedConsequences
end WeilFanoPolarization
end SchemeWeilPolarizations
section StandardPolarizationsAndWitnesses
open OrbifoldFanoBasket
/-- Standard smooth orbifold $\mathbb{Q}$-Fano basket of $\mathbb{P}^3_K$ over `ZMod 1`. -/
def projectiveThreeFanoBasket : OrbifoldFanoBasket (ZMod 1) :=
  ⟨4, 1, 0, Fin.elim0, 0, Fin.elim0, fun k ↦ k.elim0⟩

/-- Definitional unfolding of `projectiveThreeFanoBasket`. -/
lemma projectiveThreeFanoBasket_def :
  projectiveThreeFanoBasket = ⟨4, 1, 0, Fin.elim0, 0, Fin.elim0, fun k ↦ k.elim0⟩ := rfl

/-- The orbifold index of `projectiveThreeFanoBasket` is `4`. -/
@[simp, grind =] lemma projectiveThreeFanoBasket_qQ : projectiveThreeFanoBasket.qQ = 4 := rfl

/-- The self-intersection `a3` of `projectiveThreeFanoBasket` is `1`. -/
@[simp, grind =] lemma projectiveThreeFanoBasket_a3 : projectiveThreeFanoBasket.a3 = 1 := rfl

/-- `projectiveThreeFanoBasket` has `0` singular basket points. -/
@[simp, grind =] lemma projectiveThreeFanoBasket_s : projectiveThreeFanoBasket.s = 0 := rfl

/-- The orbifold Euler characteristic of `projectiveThreeFanoBasket` is
$\frac{(m+1)(m+2)(m+3)}{6}$. -/
@[simp, grind =] lemma eulerChar_projectiveThreeFanoBasket (m : ℤ) (t : ZMod 1) :
    projectiveThreeFanoBasket.eulerChar m t = (m + 1) * (m + 2) * (m + 3) / 6 := by
  rw [eulerChar_def, c2Pairing_of_s_eq_zero projectiveThreeFanoBasket_s]
  have hs : ∑ k, (projectiveThreeFanoBasket.basket k).weilCorrection
    (projectiveThreeFanoBasket.localResidue k m t) = 0 := Finset.sum_empty
  rw [hs, projectiveThreeFanoBasket_qQ, projectiveThreeFanoBasket_a3]; push_cast; ring

/-- `projectiveThreeFanoBasket` satisfies all Kawamata–Viehweg conditions. -/
theorem isKawamataViehweg_projectiveThreeFanoBasket :
    projectiveThreeFanoBasket.IsKawamataViehweg := by
  rw [isKawamataViehweg_iff]
  refine ⟨⟨by decide, by norm_num, fun k ↦ k.elim0, by decide⟩, fun k ↦ k.elim0,
    ⟨fun t ht ↦ absurd (Subsingleton.elim t 0) ht, fun n hn1 hnq t ↦ ?_⟩, ?_⟩
  · rw [eulerChar_projectiveThreeFanoBasket]
    have hn3 : n = 1 ∨ n = 2 ∨ n = 3 := by simp only [projectiveThreeFanoBasket_qQ] at hnq; omega
    rcases hn3 with rfl | rfl | rfl <;> norm_num
  · refine projectiveThreeFanoBasket.forall_exists_nat_eulerChar_of_period zero_lt_one
      (fun n hn _ ↦ ⟨1, by rw [show n = 0 by omega, eulerChar_projectiveThreeFanoBasket]; norm_num⟩)
      fun n _ ↦ ?_
    have he := eulerChar_projectiveThreeFanoBasket
    rcases Nat.even_or_odd' n with ⟨q, rfl | rfl⟩
    · exact ⟨(q + 1) * (2 * q + 3), by simp only [he]; push_cast; ring⟩
    · exact ⟨(2 * q + 3) * (q + 2), by simp only [he]; push_cast; ring⟩

/-- The Fano–Weil index of `projectiveThreeFanoBasket` is `4`. -/
@[simp, grind =] theorem fanoWeilIndex_projectiveThreeFanoBasket :
  projectiveThreeFanoBasket.fanoWeilIndex = 4 :=
  isKawamataViehweg_projectiveThreeFanoBasket.fanoWeilIndex_eq_qQ_of_s_eq_zero rfl

/-- The anticanonical volume of `projectiveThreeFanoBasket` is `64`. -/
@[simp, grind =] theorem anticanonicalVolume_projectiveThreeFanoBasket :
    projectiveThreeFanoBasket.anticanonicalVolume = 64 := by rw [anticanonicalVolume_def]; norm_num

/-- The second Chern pairing `c2Pairing` of `projectiveThreeFanoBasket` is `24`. -/
@[simp, grind =] theorem c2Pairing_projectiveThreeFanoBasket :
  projectiveThreeFanoBasket.c2Pairing = 24 := projectiveThreeFanoBasket.c2Pairing_of_s_eq_zero rfl

/-- The genus of `projectiveThreeFanoBasket` is `33`. -/
@[simp, grind =] theorem genus_projectiveThreeFanoBasket :
    projectiveThreeFanoBasket.genus = 33 := by
  rw [genus_def, eulerChar_projectiveThreeFanoBasket]; norm_num

/-- `projectiveThreeFanoBasket` satisfies Kawamata's Bogomolov–Miyaoka inequality ($64 \le 72$). -/
theorem satisfiesBogomolovMiyaoka_projectiveThreeFanoBasket :
    projectiveThreeFanoBasket.SatisfiesBogomolovMiyaoka := by
  rw [satisfiesBogomolovMiyaoka_iff, anticanonicalVolume_projectiveThreeFanoBasket,
    c2Pairing_projectiveThreeFanoBasket]; norm_num

/-- Standard smooth Weil divisor class polarization on `projectiveSpace K 3`. -/
noncomputable def projectiveThreeFanoPolarization (K : Type u) [Field K] : WeilFanoPolarization K
  (projectiveSpace K 3) (ZMod 1) := ⟨projectiveThreeFanoBasket, projectiveThreeHyperplaneClass K,
  projectiveThreeCanonicalClass K, 0⟩

/-- Definitional unfolding of `projectiveThreeFanoPolarization`. -/
lemma projectiveThreeFanoPolarization_def (K : Type u) [Field K] :
    projectiveThreeFanoPolarization K =
      ⟨projectiveThreeFanoBasket, projectiveThreeHyperplaneClass K,
        projectiveThreeCanonicalClass K, 0⟩ := rfl

/-- The underlying basket of `projectiveThreeFanoPolarization K` is `projectiveThreeFanoBasket`. -/
@[simp, grind =] lemma projectiveThreeFanoPolarization_basket (K : Type u) [Field K] :
    (projectiveThreeFanoPolarization K).basket = projectiveThreeFanoBasket := rfl

/-- The ample class of `projectiveThreeFanoPolarization K` is `projectiveThreeHyperplaneClass K`. -/
@[simp, grind =] lemma projectiveThreeFanoPolarization_ampleClass (K : Type u) [Field K] :
    (projectiveThreeFanoPolarization K).ampleClass = projectiveThreeHyperplaneClass K := rfl

/-- The canonical class of `projectiveThreeFanoPolarization K` is
`projectiveThreeCanonicalClass K`. -/
@[simp, grind =] lemma projectiveThreeFanoPolarization_canonicalClass (K : Type u) [Field K] :
    (projectiveThreeFanoPolarization K).canonicalClass = projectiveThreeCanonicalClass K := rfl

/-- The torsion homomorphism of `projectiveThreeFanoPolarization K` is `0`. -/
@[simp, grind =] lemma projectiveThreeFanoPolarization_torsionHom (K : Type u) [Field K] :
    (projectiveThreeFanoPolarization K).torsionHom = 0 := rfl

/-- `projectiveThreeFanoPolarization K` is polarized on `projectiveSpace K 3`. -/
theorem isPolarized_projectiveThreeFanoPolarization (K : Type u) [Field K] :
    (projectiveThreeFanoPolarization K).IsPolarized := by
  refine ⟨isKawamataViehweg_projectiveThreeFanoBasket, Function.injective_of_subsingleton _, ?_⟩
  change projectiveThreeCanonicalClass K + (4 : ℤ) • projectiveThreeHyperplaneClass K = 0
  rw [projectiveThreeCanonicalClass_def, neg_smul, neg_add_cancel]

/-- On `projectiveSpace K 3`, `[H]` is $\mathbb{Z}$-torsion-free modulo $\mathrm{im}(\iota)$. -/
theorem ampleClass_torsion_free_projectiveThreeFanoPolarization (K : Type u) [Field K] (m : ℤ)
    (t : ZMod 1) (h : m • (projectiveThreeFanoPolarization K).ampleClass +
      (projectiveThreeFanoPolarization K).torsionHom t = 0) : m = 0 := by
  change m • projectiveThreeHyperplaneClass K + 0 = 0 at h
  rw [add_zero] at h; exact (zsmul_projectiveThreeHyperplaneClass_eq_zero_iff K m).mp h

/-- Non-tautology witness for `WeilFanoPolarization.IsPolarized` on `projectiveSpace K 3`. -/
theorem exists_not_isPolarized_projectiveSpace_three (K : Type u) [Field K] :
    ∃ P : WeilFanoPolarization K (projectiveSpace K 3) (ZMod 2), ¬ P.IsPolarized :=
  ⟨⟨⟨0, 1, 0, Fin.elim0, 0, Fin.elim0, fun k ↦ k.elim0⟩, 0, 0, 0⟩,
    fun h ↦ by have h' : 1 ≤ 0 := h.isKawamataViehweg.one_le_qQ; omega⟩

/-- **Enriques–Fano $2$-torsion basket** over `ZMod 2` ($q_{\mathbb{Q}} = 2$, $s = 8$). -/
def enriquesFanoBasket : OrbifoldFanoBasket (ZMod 2) :=
  ⟨2, 1, 8, fun _ ↦ ⟨2, 1⟩, 1, ![0, 0, 0, 0, 1, 1, 1, 1], fun _ ↦ AddMonoidHom.id (ZMod 2)⟩

/-- Definitional unfolding of `enriquesFanoBasket`. -/
lemma enriquesFanoBasket_def : enriquesFanoBasket =
  ⟨2, 1, 8, fun _ ↦ ⟨2, 1⟩, 1, ![0, 0, 0, 0, 1, 1, 1, 1], fun _ ↦ AddMonoidHom.id (ZMod 2)⟩ := rfl

/-- The orbifold index of `enriquesFanoBasket` is `2`. -/
@[simp, grind =] lemma enriquesFanoBasket_qQ : enriquesFanoBasket.qQ = 2 := rfl

/-- The self-intersection `a3` of `enriquesFanoBasket` is `1`. -/
@[simp, grind =] lemma enriquesFanoBasket_a3 : enriquesFanoBasket.a3 = 1 := rfl

/-- `enriquesFanoBasket` has `8` singular basket points. -/
@[simp, grind =] lemma enriquesFanoBasket_s : enriquesFanoBasket.s = 8 := rfl

private lemma weilCorrection_two_one_mod (z : ℤ) :
    (⟨2, 1⟩ : ReidBasketPoint).weilCorrection z = if z % 2 = 0 then 0 else -(1 : ℚ) / 8 := by
  rcases Int.emod_two_eq_zero_or_one z with h0 | h1
  · rw [ite_eq_left_iff.mpr (absurd h0),
      ReidBasketPoint.weilCorrection_congr_emod (i₂ := 0) h0]; simp
  · rw [ite_eq_right_iff.mpr (by omega), ReidBasketPoint.weilCorrection_congr_emod (i₂ := 1) h1,
      ReidBasketPoint.weilCorrection_one_of_two_le (by decide), ReidBasketPoint.bmWeight_mk]
    norm_num

/-- The second Chern pairing `c2Pairing` of `enriquesFanoBasket` is `12`. -/
@[simp, grind =] theorem c2Pairing_enriquesFanoBasket : enriquesFanoBasket.c2Pairing = 12 := by
  rw [c2Pairing_def]; change (24 : ℚ) - ∑ _ : Fin 8, ReidBasketPoint.bmWeight ⟨2, 1⟩ = 12
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ReidBasketPoint.bmWeight_mk]; norm_num

/-- The anticanonical volume of `enriquesFanoBasket` is `8`. -/
@[simp, grind =] theorem anticanonicalVolume_enriquesFanoBasket :
    enriquesFanoBasket.anticanonicalVolume = 8 := by rw [anticanonicalVolume_def]; norm_num

private lemma eulerChar_enriquesFanoBasket_eq (m : ℤ) (t : ZMod 2) :
    enriquesFanoBasket.eulerChar m t = 1 + (m : ℚ) * ((m : ℚ) + 2) * (2 * (m : ℚ) + 2) / 12 +
      (m : ℚ) / 2 + 4 * (if (t.val : ℤ) % 2 = 0 then 0 else -(1 : ℚ) / 8) +
      4 * (if (m + (t.val : ℤ)) % 2 = 0 then 0 else -(1 : ℚ) / 8) := by
  rw [eulerChar_def, c2Pairing_enriquesFanoBasket]
  have hsum : ∑ k, (enriquesFanoBasket.basket k).weilCorrection
      (enriquesFanoBasket.localResidue k m t) = 4 * (if (t.val : ℤ) % 2 = 0 then 0 else -1 / 8) +
      4 * (if (m + t.val) % 2 = 0 then 0 else -1 / 8) := by
    change ∑ k : Fin 8, (⟨2, 1⟩ : ReidBasketPoint).weilCorrection
      (m * (![0, 0, 0, 0, 1, 1, 1, 1] k) + (t.val : ℤ)) = _
    simp only [show ∀ k : Fin 8, (![0, 0, 0, 0, 1, 1, 1, 1] : Fin 8 → ℤ) k =
      if k.val < 4 then 0 else 1 by decide, weilCorrection_two_one_mod]
    rw [Fin.sum_univ_eight]; norm_num; split_ifs <;> norm_num
  rw [hsum, enriquesFanoBasket_qQ, enriquesFanoBasket_a3]; push_cast; ring

/-- `enriquesFanoBasket` over `ZMod 2` is a Kawamata–Viehweg orbifold $\mathbb{Q}$-Fano basket. -/
theorem isKawamataViehweg_enriquesFanoBasket : enriquesFanoBasket.IsKawamataViehweg := by
  have hz2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
  have hv0 : (0 : ZMod 2).val = 0 := rfl; have hv1 : (1 : ZMod 2).val = 1 := rfl
  have hwf : ∀ k, (enriquesFanoBasket.basket k).IsWellFormed := fun _ ↦ by
    change ReidBasketPoint.IsWellFormed ⟨2, 1⟩; rw [ReidBasketPoint.isWellFormed_iff]; decide
  have hbm : ∑ k : Fin enriquesFanoBasket.s, (enriquesFanoBasket.basket k).bmWeight < 24 := by
    have hc := c2Pairing_enriquesFanoBasket; rw [c2Pairing_def] at hc; linarith
  refine ⟨⟨by decide, by norm_num, hwf, hbm⟩, by decide, ⟨?_, ?_⟩, ?_⟩
  · intro t ht; rcases hz2 t with rfl | rfl
    exacts [absurd rfl ht, by rw [eulerChar_enriquesFanoBasket_eq, hv1]; norm_num]
  · intro n hn1 hnq t; obtain rfl : n = 1 := by simp only [enriquesFanoBasket_qQ] at hnq; omega
    rcases hz2 t with rfl | rfl <;> rw [eulerChar_enriquesFanoBasket_eq] <;>
      simp only [hv0, hv1] <;> norm_num
  · refine enriquesFanoBasket.forall_exists_nat_eulerChar_of_period (L := 2) (by decide) ?_ ?_
    · intro n hn t; rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;>
        rcases hz2 t with rfl | rfl
      exacts [⟨1, by simp⟩, ⟨0, by rw [eulerChar_enriquesFanoBasket_eq, hv1]; norm_num⟩,
        ⟨2, by rw [eulerChar_enriquesFanoBasket_eq, hv0]; norm_num⟩,
        ⟨2, by rw [eulerChar_enriquesFanoBasket_eq, hv1]; norm_num⟩]
    · intro n t; refine ⟨n * (n + 4) + 5, ?_⟩
      have hdvd := enriquesFanoBasket.eulerChar_add_sub_of_dvd (n : ℤ) 2 t fun _ ↦ dvd_rfl
      rw [c2Pairing_enriquesFanoBasket, enriquesFanoBasket_qQ, enriquesFanoBasket_a3] at hdvd
      push_cast at hdvd ⊢; linarith

/-- `enriquesFanoBasket` satisfies Kawamata's Bogomolov–Miyaoka inequality ($8 \le 36$). -/
theorem satisfiesBogomolovMiyaoka_enriquesFanoBasket :
    enriquesFanoBasket.SatisfiesBogomolovMiyaoka := by
  rw [satisfiesBogomolovMiyaoka_iff, anticanonicalVolume_enriquesFanoBasket,
    c2Pairing_enriquesFanoBasket]; norm_num

/-- On `enriquesFanoBasket`, $q_{\mathrm{W}}(B) = 1 < 2 = q_{\mathbb{Q}}(B)$. -/
@[simp, grind =] theorem fanoWeilIndex_enriquesFanoBasket :
    enriquesFanoBasket.fanoWeilIndex = 1 := by
  refine isKawamataViehweg_enriquesFanoBasket.fanoWeilIndex_eq_one_of_forall_nsmul_ne_M0
    fun k hk2 hkd ↦ ?_
  have hk : k = 2 := le_antisymm (Nat.le_of_dvd (by decide) hkd) hk2; subst hk; decide

/-- Positive non-vacuity witness for `IsKawamataViehweg` over `ZMod 2`. -/
theorem exists_isKawamataViehweg_zmod_two : ∃ B, IsKawamataViehweg (T := ZMod 2) B :=
  ⟨enriquesFanoBasket, isKawamataViehweg_enriquesFanoBasket⟩

/-- Negative non-vacuity witness for `IsKawamataViehweg` over `ZMod 2`. -/
theorem exists_not_isKawamataViehweg_zmod_two : ∃ B, ¬ IsKawamataViehweg (T := ZMod 2) B :=
  ⟨⟨5, 1, 0, Fin.elim0, 0, Fin.elim0, fun k ↦ k.elim0⟩,
    fun h ↦ absurd (h.qQ_le_four_of_s_eq_zero rfl) (by decide)⟩

/-- Positive non-vacuity witness for `SatisfiesBogomolovMiyaoka` over `ZMod 2`. -/
theorem exists_satisfiesBogomolovMiyaoka_zmod_two :
    ∃ B, SatisfiesBogomolovMiyaoka (T := ZMod 2) B :=
  ⟨enriquesFanoBasket, satisfiesBogomolovMiyaoka_enriquesFanoBasket⟩

/-- Negative non-vacuity witness for `SatisfiesBogomolovMiyaoka` over `ZMod 2`. -/
theorem exists_not_satisfiesBogomolovMiyaoka_zmod_two :
    ∃ B, ¬ SatisfiesBogomolovMiyaoka (T := ZMod 2) B :=
  ⟨⟨4, 2, 0, Fin.elim0, 0, Fin.elim0, fun k ↦ k.elim0⟩, by
    rw [satisfiesBogomolovMiyaoka_iff, anticanonicalVolume_def, c2Pairing_of_s_eq_zero rfl]
    norm_num⟩

/-- Affine $3$-space `affineThreeSpace K` admits no projective threefold Weil Fano polarization. -/
theorem not_exists_weilFanoPolarization_affineThreeSpace (K : Type u) [Field K] (T : Type v)
    [AddCommGroup T] : ¬ ∃ (hX : (affineThreeSpace K).IsProjectiveThreefoldOver K) (P :
    @WeilFanoPolarization K inferInstance (affineThreeSpace K) inferInstance hX T inferInstance),
    P.IsPolarized := by rintro ⟨hX, -⟩; exact not_isProjectiveThreefoldOver_affineThreeSpace K hX

/-- Projective $2$-space `projectiveSpace K 2` admits no projective threefold polarization. -/
theorem not_exists_weilFanoPolarization_projectiveSpace_two (K : Type u) [Field K] (T : Type v)
    [AddCommGroup T] : ¬ ∃ (hX : (projectiveSpace K 2).IsProjectiveThreefoldOver K) (P :
    @WeilFanoPolarization K inferInstance (projectiveSpace K 2) inferInstance hX T inferInstance),
    P.IsPolarized := by
  rintro ⟨hX, -⟩; exact not_isThreefoldOver_projectiveSpace_two K hX.toIsThreefoldOver
end StandardPolarizationsAndWitnesses
end AlgebraicGeometry
end
