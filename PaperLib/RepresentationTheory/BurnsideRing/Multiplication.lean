module

public import PaperLib.RepresentationTheory.BurnsideRing.BurnsideModule

/-!
# Burnside Ring Multiplication, Commutative Ring Structure, and Structure Constants

This module equips the Burnside module $A(G)$ of a finite group $G$ with its commutative ring
structure induced by the Cartesian product of finite $G$-sets, connects the Burnside class $[X]$ of
a finite $G$-set $X$ to `MulAction.mark` and `MulAction.orbitTypeMark`, establishes the ring
homomorphisms $\Phi_L : A(G) \to \mathbb{Z}$ and the injective total mark ring homomorphism
$\Phi : A(G) \to \prod_{(L) \in \Phi(G)} \mathbb{Z}$, and proves the downward recurrence formula
for basis products $(H) \cdot (K)$ together with the leading-term decomposition of generator
squares $(H)^2 = |W(H)| \cdot (H) + c$.

## Main declarations

- `BurnsideRing.ofMulAction`, `BurnsideRing.mark_ofMulAction`,
  `BurnsideRing.mark_ofMulAction_eq_mulAction_mark`, `BurnsideRing.mark_ofMulAction_orbitType`:
  Burnside class $[X] \in A(G)$ of a $G$-set $X$ and agreement of `BurnsideRing.mark` with
  `MulAction.mark` and `MulAction.orbitTypeMark` on finite $G$-sets.
- `BurnsideRing.basisMul`, `BurnsideRing.instMul`, `BurnsideRing.instOne`,
  `BurnsideRing.instCommRing`, `BurnsideRing.ofMulAction_sum`, `BurnsideRing.ofMulAction_prod`,
  `BurnsideRing.ofMulAction_congr`: bilinear multiplication on $A(G)$, commutative ring structure,
  and additivity/multiplicativity/equivariance invariance of $[X]$.
- `BurnsideRing.coeff_basis_mul_basis_eq_orbitCount`,
  `BurnsideRing.coeff_basis_mul_basis_eq_zero_of_not_le`,
  `BurnsideRing.coeff_basis_mul_basis_recurrence`, `BurnsideRing.coeff_basis_mul_self`,
  `BurnsideRing.basisMulSelfLower`, `BurnsideRing.exists_basis_mul_self_decomposition`: structure
  constants of $(H) \cdot (K)$ and leading-coefficient decomposition of $(H)^2$.
- `BurnsideRing.markRingHom`, `BurnsideRing.totalMarkRingHom`,
  `BurnsideRing.totalMarkRingHom_injective`: bundled mark ring homomorphisms and joint injectivity.
-/

@[expose] public section

open scoped Pointwise

namespace BurnsideRing

section Multiplication

variable {G : Type*} [Group G]

/-- The element $[X] \in A(G)$ associated with a $G$-set $X$, whose coefficient at each orbit type
$o \in \Phi(G)$ is the number $n_o(X)$ of $o$-orbits in $X$. -/
noncomputable def ofMulAction [Finite G] (X : Type*) [MulAction G X] : BurnsideRing G :=
  ⟨Finsupp.equivFunOnFinite.symm fun o ↦ (MulAction.orbitCount X o : ℤ)⟩

/-- Unfolding lemma for `BurnsideRing.ofMulAction`. -/
lemma ofMulAction_def [Finite G] (X : Type*) [MulAction G X] :
    ofMulAction (G := G) X =
      ⟨Finsupp.equivFunOnFinite.symm fun o ↦ (MulAction.orbitCount X o : ℤ)⟩ := rfl

/-- The coefficient of `BurnsideRing.ofMulAction X` at $o$ is `MulAction.orbitCount X o`. -/
@[simp, grind =]
lemma coeff_ofMulAction [Finite G] (X : Type*) [MulAction G X] (o : OrbitType G) :
    (ofMulAction X).coeff o = (MulAction.orbitCount X o : ℤ) := rfl

/-- For any finite $G$-set $X$ and subgroup $L \le G$, evaluating `BurnsideRing.mark` at
`OrbitType.mk L` on `[X]` gives the cardinality $|X^L|$ of `MulAction.fixedPointsSet L X`. -/
theorem mark_ofMulAction [Finite G] (X : Type*) [MulAction G X] [Finite X] (L : Subgroup G) :
    mark (OrbitType.mk L) (ofMulAction X) = (Nat.card (MulAction.fixedPointsSet L X) : ℤ) := by
  rw [mark_apply, MulAction.card_fixedPointsSet_eq_sum_orbitCount]
  simp only [coeff_ofMulAction, Nat.cast_sum, Nat.cast_mul]

/-- For any finite $G$-set $X$ and subgroup $L \le G$, evaluating `BurnsideRing.mark` at
`OrbitType.mk L` on `[X]` agrees with `MulAction.mark L X`. -/
theorem mark_ofMulAction_eq_mulAction_mark [Finite G] (X : Type*) [MulAction G X] [Finite X]
    (L : Subgroup G) :
    mark (OrbitType.mk L) (ofMulAction X) = (MulAction.mark L X : ℤ) := by
  rw [mark_ofMulAction, MulAction.card_fixedPointsSet_eq_mark]

/-- For any finite $G$-set $X$ and orbit type $o_L \in \Phi(G)$, evaluating `BurnsideRing.mark oL`
on `[X]` equals `MulAction.orbitTypeMark oL X`. -/
@[simp, grind =]
theorem mark_ofMulAction_orbitType [Finite G] (X : Type*) [MulAction G X] [Finite X]
    (oL : OrbitType G) :
    mark oL (ofMulAction X) = (MulAction.orbitTypeMark oL X : ℤ) :=
  OrbitType.ind (fun L ↦ mark_ofMulAction_eq_mulAction_mark X L) oL

/-- The Burnside element of an empty $G$-set is $0 \in A(G)$. -/
@[simp, grind =] lemma ofMulAction_of_isEmpty [Finite G] (X : Type*) [MulAction G X] [IsEmpty X] :
    ofMulAction (G := G) X = 0 := ext_coeff fun o ↦ by simp

/-- The Burnside element of the homogeneous space $G / H$ is the basis generator $(H) \in A(G)$. -/
@[simp]
lemma ofMulAction_quotient [Finite G] (H : Subgroup G) :
    ofMulAction (G ⧸ H) = basis (OrbitType.mk H) :=
  mark_injective fun oL ↦ OrbitType.ind (fun L ↦ by
    rw [mark_ofMulAction, MulAction.card_fixedPointsSet_quotient_eq_subconjugateCount_mul_weylCard,
      mark_basis, Nat.cast_mul]) oL

/-- The Burnside element of a disjoint union $X \oplus Y$ of finite $G$-sets is $[X] + [Y]$. -/
theorem ofMulAction_sum [Finite G] (X Y : Type*) [MulAction G X] [MulAction G Y]
    [Finite X] [Finite Y] :
    ofMulAction (G := G) (X ⊕ Y) = ofMulAction X + ofMulAction Y :=
  mark_injective fun oL ↦ OrbitType.ind (fun L ↦ by
    rw [mark_ofMulAction_eq_mulAction_mark, map_add, mark_ofMulAction_eq_mulAction_mark,
      mark_ofMulAction_eq_mulAction_mark, MulAction.mark_sum, Nat.cast_add]) oL

/-- A $G$-equivariant bijection $e : X \simeq Y$ between finite $G$-sets induces $[X] = [Y]$ in
$A(G)$. -/
theorem ofMulAction_congr [Finite G] {X Y : Type*} [MulAction G X] [MulAction G Y]
    [Finite X] [Finite Y] (e : X ≃ Y) (he : MulAction.IsEquivariant G e) :
    ofMulAction (G := G) X = ofMulAction Y :=
  mark_injective fun oL ↦ by
    rw [mark_ofMulAction_orbitType, mark_ofMulAction_orbitType,
      MulAction.orbitTypeMark_congr oL e he]

/-- The product of two basis generators $(H), (K) \in \Phi(G)$ in $A(G)$, defined as the Burnside
class of $(G/H) \times (G/K)$ under the diagonal $G$-action. -/
noncomputable def basisMul [Finite G] (oH oK : OrbitType G) : BurnsideRing G :=
  ofMulAction ((G ⧸ oH.out) × (G ⧸ oK.out))

/-- Unfolding lemma for `BurnsideRing.basisMul`. -/
lemma basisMul_def [Finite G] (oH oK : OrbitType G) :
    basisMul oH oK = ofMulAction ((G ⧸ oH.out) × (G ⧸ oK.out)) := rfl

/-- The mark $\Phi_L$ of `BurnsideRing.basisMul oH oK` equals the product of the marks of
`BurnsideRing.basis oH` and `BurnsideRing.basis oK`. -/
@[simp, grind =]
theorem mark_basisMul [Finite G] (oL oH oK : OrbitType G) :
    mark oL (basisMul oH oK) = mark oL (basis oH) * mark oL (basis oK) :=
  OrbitType.ind (fun L ↦ by
    rw [basisMul_def, mark_ofMulAction_eq_mulAction_mark, MulAction.mark_prod,
      ← MulAction.card_fixedPointsSet_eq_mark, ← MulAction.card_fixedPointsSet_eq_mark,
      MulAction.card_fixedPointsSet_quotient_eq_subconjugateCount_mul_weylCard,
      MulAction.card_fixedPointsSet_quotient_eq_subconjugateCount_mul_weylCard,
      OrbitType.mk_out, OrbitType.mk_out, mark_basis, mark_basis]
    push_cast; ring) oL

/-- Multiplication on the Burnside ring $A(G)$, extending `BurnsideRing.basisMul` bilinearly. -/
noncomputable instance instMul [Finite G] : Mul (BurnsideRing G) where
  mul a b := ∑ oH : OrbitType G, ∑ oK : OrbitType G, (a.coeff oH * b.coeff oK) • basisMul oH oK

/-- Unfolding lemma for multiplication in the Burnside ring $A(G)$. -/
lemma mul_def [Finite G] (a b : BurnsideRing G) :
    a * b = ∑ oH : OrbitType G, ∑ oK : OrbitType G, (a.coeff oH * b.coeff oK) • basisMul oH oK :=
  rfl

/-- Multiplicative identity $1_{A(G)} := (G)$ of the Burnside ring $A(G)$. -/
noncomputable instance instOne : One (BurnsideRing G) where
  one := basis ⊤

/-- Unfolding lemma for the multiplicative identity $1_{A(G)} = (\top)$ of $A(G)$. -/
lemma one_def : (1 : BurnsideRing G) = basis ⊤ := rfl

/-- Evaluating `BurnsideRing.mark oL` at $1 \in A(G)$ yields $1$. -/
@[simp, grind =]
lemma mark_one (oL : OrbitType G) : mark oL 1 = 1 := by
  rw [one_def]
  exact mark_basis_top oL

/-- The Burnside element of any nonempty subsingleton $G$-set is $1_{A(G)} = (G)$. -/
lemma ofMulAction_of_subsingleton [Finite G] (X : Type*) [MulAction G X]
    [Subsingleton X] [Nonempty X] :
    ofMulAction (G := G) X = 1 :=
  mark_injective fun oL ↦ OrbitType.ind (fun L ↦ by
    rw [mark_ofMulAction_eq_mulAction_mark, MulAction.mark_of_subsingleton, Nat.cast_one,
      mark_one]) oL

/-- The Burnside element of a one-point $G$-set is $1_{A(G)} = (G)$. -/
@[simp, grind =] lemma ofMulAction_of_unique [Finite G] (X : Type*) [MulAction G X] [Unique X] :
    ofMulAction (G := G) X = 1 := ofMulAction_of_subsingleton X

/-- The mark map $\Phi_L : A(G) \to \mathbb{Z}$ preserves multiplication:
$\Phi_L(a \cdot b) = \Phi_L(a) \cdot \Phi_L(b)$. -/
@[simp, grind =]
theorem mark_mul [Finite G] (oL : OrbitType G) (a b : BurnsideRing G) :
    mark oL (a * b) = mark oL a * mark oL b := by
  rw [mul_def]
  simp only [map_sum, mark_zsmul, mark_basisMul, mark_basis]
  rw [mark_apply oL a, mark_apply oL b, Finset.sum_mul]
  refine Finset.sum_congr rfl fun oH _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun oK _ ↦ by ring

/-- The product of two basis generators $(H)$ and $(K)$ in `BurnsideRing G` equals
`BurnsideRing.basisMul oH oK`. -/
@[simp, grind =]
theorem basis_mul_basis_eq_basisMul [Finite G] (oH oK : OrbitType G) :
    basis oH * basis oK = basisMul oH oK :=
  mark_injective fun oL ↦ by rw [mark_mul, mark_basisMul]

/-- The Burnside element of the Cartesian product $X \times Y$ of finite $G$-sets is $[X] \cdot [Y]$
in $A(G)$. -/
theorem ofMulAction_prod [Finite G] (X Y : Type*) [MulAction G X] [MulAction G Y]
    [Finite X] [Finite Y] :
    ofMulAction (G := G) (X × Y) = ofMulAction X * ofMulAction Y :=
  mark_injective fun oL ↦ OrbitType.ind (fun L ↦ by
    rw [mark_mul, mark_ofMulAction_eq_mulAction_mark, mark_ofMulAction_eq_mulAction_mark,
      mark_ofMulAction_eq_mulAction_mark, MulAction.mark_prod, Nat.cast_mul]) oL

/-- For any subgroups $H, K \le G$ and orbit type $o_L = (L) \in \Phi(G)$, the coefficient
$n_L = \mathrm{coeff}^L((H) \cdot (K))$ is the number of $(L)$-orbits in $(G/H) \times (G/K)$ under
the diagonal action of $G$. -/
theorem coeff_basis_mul_basis_eq_orbitCount [Finite G] (H K : Subgroup G) (oL : OrbitType G) :
    (basis (OrbitType.mk H) * basis (OrbitType.mk K)).coeff oL =
      (MulAction.orbitCount ((G ⧸ H) × (G ⧸ K)) oL : ℤ) := by
  rw [← ofMulAction_quotient H, ← ofMulAction_quotient K, ← ofMulAction_prod, coeff_ofMulAction]

/-- If $(L)$ is not subconjugate to both $(H)$ and $(K)$, then the coefficient
$n_L = \mathrm{coeff}^L((H) \cdot (K))$ in $(H) \cdot (K)$ is zero. -/
theorem coeff_basis_mul_basis_eq_zero_of_not_le [Finite G] {oH oK oL : OrbitType G}
    (h : ¬ (oL ≤ oH) ∨ ¬ (oL ≤ oK)) : (basis oH * basis oK).coeff oL = 0 := by
  induction oH using OrbitType.ind with | h H =>
  induction oK using OrbitType.ind with | h K =>
    rw [coeff_basis_mul_basis_eq_orbitCount, Nat.cast_eq_zero, MulAction.orbitCount_def,
      Nat.card_eq_zero]
    refine Or.inl ⟨fun ⟨q, hq⟩ ↦ ?_⟩
    induction q using Quotient.inductionOn with | h p =>
      rw [MulAction.orbitTypeOfOrbit_mk] at hq
      have hleH : oL ≤ OrbitType.mk H := by
        rw [← hq, ← MulAction.orbitType_stabilizer_quotient H p.1, OrbitType.mk_le_mk_iff]
        exact ⟨1, by rw [map_one, one_smul]; exact fun g hg ↦ congr_arg Prod.fst hg⟩
      have hleK : oL ≤ OrbitType.mk K := by
        rw [← hq, ← MulAction.orbitType_stabilizer_quotient K p.2, OrbitType.mk_le_mk_iff]
        exact ⟨1, by rw [map_one, one_smul]; exact fun g hg ↦ congr_arg Prod.snd hg⟩
      exact h.elim (fun hnotH ↦ hnotH hleH) (fun hnotK ↦ hnotK hleK)

/-- Downward recurrence formula for the structure constants of $(H) \cdot (K)$ in $A(G)$. -/
theorem coeff_basis_mul_basis_recurrence [Finite G] [DecidableLT (OrbitType G)]
    (oH oK oL : OrbitType G) :
    (basis oH * basis oK).coeff oL =
      ((OrbitType.subconjugateCount oL oH : ℤ) * (oH.weylCard : ℤ) *
          ((OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ)) -
        ∑ oM ∈ Finset.univ.filter (oL < ·),
          (basis oH * basis oK).coeff oM *
            (OrbitType.subconjugateCount oL oM : ℤ) * (oM.weylCard : ℤ)) /
        (oL.weylCard : ℤ) := by
  rw [coeff_eq_mark_sub_sum_div_weylCard (basis oH * basis oK) oL,
    mark_mul, mark_basis, mark_basis]

/-- Commutative ring structure on the Burnside ring $A(G)$ for a finite group $G$. -/
noncomputable instance instCommRing [Finite G] : CommRing (BurnsideRing G) :=
  { (inferInstance : AddCommGroup (BurnsideRing G)) with
    mul := (· * ·)
    one := 1
    mul_assoc := fun a b c ↦ mark_injective fun oL ↦ by simp [mul_assoc]
    one_mul := fun a ↦ mark_injective fun oL ↦ by simp
    mul_one := fun a ↦ mark_injective fun oL ↦ by simp
    left_distrib := fun a b c ↦ mark_injective fun oL ↦ by simp [mul_add]
    right_distrib := fun a b c ↦ mark_injective fun oL ↦ by simp [add_mul]
    zero_mul := fun a ↦ mark_injective fun oL ↦ by simp
    mul_zero := fun a ↦ mark_injective fun oL ↦ by simp
    mul_comm := fun a b ↦ mark_injective fun oL ↦ by simp [mul_comm] }

/-- Left multiplication by the top generator $(G)$ is the identity on $A(G)$: $(G) \cdot a = a$. -/
@[simp, grind =] theorem basis_top_mul [Finite G] (a : BurnsideRing G) : basis ⊤ * a = a := by
  rw [← one_def, one_mul]

/-- Right multiplication by the top generator $(G)$ is the identity on $A(G)$: $a \cdot (G) = a$. -/
@[simp, grind =] theorem mul_basis_top [Finite G] (a : BurnsideRing G) : a * basis ⊤ = a := by
  rw [← one_def, mul_one]

/-- Leading coefficient of the square of a basis generator: for any $o_H = (H) \in \Phi(G)$,
$\mathrm{coeff}^H((H)^2) = |W(H)|$. -/
theorem coeff_basis_mul_self [Finite G] (oH : OrbitType G) :
    (basis oH * basis oH).coeff oH = (oH.weylCard : ℤ) := by
  classical
  rw [coeff_basis_mul_basis_recurrence oH oH oH, OrbitType.subconjugateCount_self, Nat.cast_one,
    one_mul]
  have hsum : (∑ oM ∈ Finset.univ.filter (oH < ·),
      (basis oH * basis oH).coeff oM *
        (OrbitType.subconjugateCount oH oM : ℤ) * (oM.weylCard : ℤ)) = 0 :=
    Finset.sum_eq_zero fun oM hoM ↦ by
      have hoM' := (Finset.mem_filter.mp hoM).2
      rw [coeff_basis_mul_basis_eq_zero_of_not_le (Or.inl (not_le_of_gt hoM')), zero_mul, zero_mul]
  have hpos : (oH.weylCard : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (OrbitType.weylCard_pos oH))
  rw [hsum, sub_zero, Int.mul_ediv_cancel _ hpos]

/-- The strictly lower-order remainder $c := (H)^2 - |W(H)| \cdot (H) \in A(G)$ in the square of
a basis generator $o_H = (H) \in \Phi(G)$. -/
noncomputable def basisMulSelfLower [Finite G] (oH : OrbitType G) : BurnsideRing G :=
  basis oH * basis oH - (oH.weylCard : ℤ) • basis oH

/-- Unfolding lemma for `BurnsideRing.basisMulSelfLower`. -/
lemma basisMulSelfLower_def [Finite G] (oH : OrbitType G) :
    basisMulSelfLower oH = basis oH * basis oH - (oH.weylCard : ℤ) • basis oH := rfl

/-- For any orbit type $o_H = (H) \in \Phi(G)$, $(H)^2 = |W(H)| \cdot (H) + c$ where $c$ is
`BurnsideRing.basisMulSelfLower oH`. -/
lemma basis_mul_self_eq_add_basisMulSelfLower [Finite G] (oH : OrbitType G) :
    basis oH * basis oH = (oH.weylCard : ℤ) • basis oH + basisMulSelfLower oH :=
  (add_sub_cancel _ _).symm

/-- Every orbit type $o_L$ with non-zero coefficient in `BurnsideRing.basisMulSelfLower oH`
satisfies $o_L < o_H$. -/
lemma lt_of_coeff_basisMulSelfLower_ne_zero [Finite G] {oH oL : OrbitType G}
    (hne : (basisMulSelfLower oH).coeff oL ≠ 0) : oL < oH := by
  have hne_oH : oL ≠ oH := fun h ↦ hne (by
    rw [h, basisMulSelfLower_def, coeff_sub, coeff_basis_mul_self, coeff_zsmul, coeff_basis_self,
      mul_one, sub_self])
  refine lt_of_le_of_ne (by_contra fun hnotle ↦ hne ?_) hne_oH
  rw [basisMulSelfLower_def, coeff_sub, coeff_zsmul,
    coeff_basis_mul_basis_eq_zero_of_not_le (Or.inl hnotle),
    coeff_basis_of_ne (Ne.symm hne_oH), mul_zero, sub_zero]

/-- For any orbit type $o_H = (H) \in \Phi(G)$, $(H)^2 = |W(H)| \cdot (H) + c$ where $c \in A(G)$
is supported strictly below $o_H$. -/
theorem exists_basis_mul_self_decomposition [Finite G] (oH : OrbitType G) :
    ∃ c : BurnsideRing G,
      basis oH * basis oH = (oH.weylCard : ℤ) • basis oH + c ∧
        ∀ oL : OrbitType G, c.coeff oL ≠ 0 → oL < oH :=
  ⟨basisMulSelfLower oH, basis_mul_self_eq_add_basisMulSelfLower oH,
    fun _ ↦ lt_of_coeff_basisMulSelfLower_ne_zero⟩

/-- The mark map $\Phi_L : A(G) \to \mathbb{Z}$ as a bundled ring homomorphism for a finite group
$G$. -/
noncomputable def markRingHom [Finite G] (oL : OrbitType G) : BurnsideRing G →+* ℤ where
  toFun := mark oL
  map_one' := mark_one oL
  map_mul' := mark_mul oL
  map_zero' := map_zero (mark oL)
  map_add' := map_add (mark oL)

/-- Explicit structure unfolding lemma for `BurnsideRing.markRingHom`. -/
lemma markRingHom_def [Finite G] (oL : OrbitType G) : markRingHom oL =
    { toFun := mark oL, map_one' := mark_one oL, map_mul' := mark_mul oL
      map_zero' := map_zero (mark oL), map_add' := map_add (mark oL) } := rfl

/-- Applying `BurnsideRing.markRingHom oL` agrees with `BurnsideRing.mark oL`. -/
@[simp, grind =] lemma markRingHom_apply [Finite G] (oL : OrbitType G) (a : BurnsideRing G) :
    markRingHom oL a = mark oL a := rfl

/-- The total mark ring homomorphism $\Phi : A(G) \to \prod_{o_L \in \Phi(G)} \mathbb{Z}$
assembling all fixed-point mark homomorphisms $\Phi_L$. -/
noncomputable def totalMarkRingHom [Finite G] : BurnsideRing G →+* (OrbitType G → ℤ) :=
  RingHom.pi markRingHom

/-- Unfolding lemma for `BurnsideRing.totalMarkRingHom`. -/
lemma totalMarkRingHom_def [Finite G] :
    (totalMarkRingHom : BurnsideRing G →+* (OrbitType G → ℤ)) = RingHom.pi markRingHom := rfl

/-- Evaluating `BurnsideRing.totalMarkRingHom a` at $o_L$ returns `BurnsideRing.mark oL a`. -/
@[simp, grind =] lemma totalMarkRingHom_apply [Finite G] (a : BurnsideRing G) (oL : OrbitType G) :
    totalMarkRingHom a oL = mark oL a := rfl

/-- For a finite group $G$, the total mark ring homomorphism
$\Phi : A(G) \to \prod_{o_L \in \Phi(G)} \mathbb{Z}$ is injective. -/
theorem totalMarkRingHom_injective [Finite G] :
    Function.Injective (totalMarkRingHom (G := G)) :=
  fun _ _ h ↦ mark_injective (congr_fun h)

end Multiplication

section Witnesses

/-- Non-vacuity witness in the Burnside ring $A(S_3)$: squaring the free-orbit generator
$(\{1\}) = \bot$ has leading coefficient $6$ at $\bot$ and total mark $36$ at $\bot$. -/
theorem coeff_basis_bot_mul_self_perm_fin_three :
    (basis (⊥ : OrbitType (Equiv.Perm (Fin 3))) * basis ⊥).coeff ⊥ = 6 ∧
      totalMarkRingHom
        (basis (⊥ : OrbitType (Equiv.Perm (Fin 3))) * basis ⊥) ⊥ = 36 := by
  have hcard : ((⊥ : OrbitType (Equiv.Perm (Fin 3))).weylCard : ℤ) = 6 := by
    rw [OrbitType.weylCard_bot, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl
  refine ⟨(coeff_basis_mul_self ⊥).trans hcard, ?_⟩
  rw [totalMarkRingHom_apply, mark_mul, mark_basis, OrbitType.subconjugateCount_self,
    Nat.cast_one, one_mul, hcard]
  norm_num

end Witnesses

end BurnsideRing
