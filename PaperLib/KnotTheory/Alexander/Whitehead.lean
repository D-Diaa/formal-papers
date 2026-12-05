module

public import PaperLib.KnotTheory.Alexander.Borromean
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic

/-!
# $m$-Whitehead Link Groups, Two-Generator Models, and Heisenberg Representations

$(1/m)$-Dehn filling $\theta_m : G_B \twoheadrightarrow G_{W_m}$ of the Borromean link group,
two-generator presentation equivalence $G_{W_m} \xrightarrow{\sim} G_{W_m}^{(2)}$, abelianization
$G_{W_m}^{\mathrm{ab}} \simeq \mathbb{Z}^2$, integer Heisenberg representations
$\rho_m : G_{W_m} \to H_3(\mathbb{Z})$, and infinite-order and nontriviality theorems for
`PaperLib.KnotTheory.WhiteheadLinkGroup` and `PaperLib.KnotTheory.BorromeanGroup`.

## Main definitions

- `PaperLib.KnotTheory.WhiteheadLinkGroup`, `PaperLib.KnotTheory.WhiteheadLinkGroup.dehnRel`,
  `PaperLib.KnotTheory.WhiteheadLinkGroup.a`, `PaperLib.KnotTheory.WhiteheadLinkGroup.b`,
  `PaperLib.KnotTheory.WhiteheadLinkGroup.c`, `PaperLib.KnotTheory.WhiteheadLinkGroup.lift`,
  `PaperLib.KnotTheory.WhiteheadLinkGroup.dehnFillHom`,
  `PaperLib.KnotTheory.WhiteheadLinkGroup.WhiteheadLinkGroupTwo`,
  `PaperLib.KnotTheory.WhiteheadLinkGroup.twoGenEquiv`,
  `PaperLib.KnotTheory.WhiteheadLinkGroup.abelianizationEquiv`,
  `PaperLib.KnotTheory.WhiteheadLinkGroup.heisenbergRep`.

## Main results

- `PaperLib.KnotTheory.WhiteheadLinkGroup.dehnFillHom_surjective`,
  `PaperLib.KnotTheory.WhiteheadLinkGroup.heisenbergRep_longitude_zpow`,
  `PaperLib.KnotTheory.WhiteheadLinkGroup.heisenbergRep_c_zpow`,
  `PaperLib.KnotTheory.WhiteheadLinkGroup.not_isOfFinOrder_a`,
  `PaperLib.KnotTheory.WhiteheadLinkGroup.not_isOfFinOrder_b`,
  `PaperLib.KnotTheory.WhiteheadLinkGroup.not_isOfFinOrder_longitude`,
  `PaperLib.KnotTheory.WhiteheadLinkGroup.not_isOfFinOrder_c`.
- `PaperLib.KnotTheory.BorromeanGroup.not_isOfFinOrder_a`,
  `PaperLib.KnotTheory.BorromeanGroup.not_isOfFinOrder_b`,
  `PaperLib.KnotTheory.BorromeanGroup.not_isOfFinOrder_c`,
  `PaperLib.KnotTheory.BorromeanGroup.not_isOfFinOrder_commutator_b_a_inv`,
  `PaperLib.KnotTheory.BorromeanGroup.not_isOfFinOrder_commutator_c_b_inv`,
  `PaperLib.KnotTheory.BorromeanGroup.not_isOfFinOrder_commutator_a_c_inv`,
  `PaperLib.KnotTheory.BorromeanGroup.instNontrivial`.

## References

- D. Rolfsen, *Knots and Links*, Mathematics Lecture Series 7, Publish or Perish, 1976,
  ISBN 0-914098-16-0.
- J. Milnor, *Link Groups*, Ann. of Math. (2) 59 (1954), 177–195, doi:10.2307/1969685.
-/

public section

open scoped commutatorElement

namespace PaperLib.KnotTheory

private lemma not_isOfFinOrder_of_hom {G H : Type*} [Group G] [Group H] (f : G →* H) {g : G}
    (hg : ¬ IsOfFinOrder (f g)) : ¬ IsOfFinOrder g := by
  rw [isOfFinOrder_iff_pow_eq_one] at hg ⊢
  exact fun ⟨n, hn, hpow⟩ ↦ hg ⟨n, hn, by rw [← map_pow, hpow, map_one]⟩

private lemma not_isOfFinOrder_of_zpow_ne_one {G : Type*} [Group G] {g : G}
    (h : ∀ k : ℤ, k ≠ 0 → g ^ k ≠ 1) : ¬ IsOfFinOrder g := by
  rw [isOfFinOrder_iff_pow_eq_one]
  exact fun ⟨n, hn, hpow⟩ ↦ h (n : ℤ) (Int.natCast_ne_zero.mpr hn.ne') (by simpa using hpow)

/-! ### The $m$-Whitehead Link Group, Two-Generator Model, and Heisenberg Representation -/

namespace WhiteheadLinkGroup

/-- Dehn-filling relator $x_2 [x_1, x_0^{-1}]^m \in F_3$ for $m \in \mathbb{Z}$. -/
def dehnRel (m : ℤ) : FreeGroup (Fin 3) :=
  FreeGroup.of (2 : Fin 3) * ⁅FreeGroup.of (1 : Fin 3), (FreeGroup.of (0 : Fin 3))⁻¹⁆ ^ m

lemma dehnRel_def (m : ℤ) : dehnRel m =
    FreeGroup.of (2 : Fin 3) * ⁅FreeGroup.of (1 : Fin 3), (FreeGroup.of (0 : Fin 3))⁻¹⁆ ^ m := by
  rw [dehnRel]

/-- Three-relator defining set $\{r, s, x_2 [x_1, x_0^{-1}]^m\} \subseteq F_3$ of $G_{W_m}$. -/
def relSet (m : ℤ) : Set (FreeGroup (Fin 3)) :=
  {BorromeanGroup.relR, BorromeanGroup.relS, dehnRel m}

@[simp, grind =] lemma mem_relSet_iff (m : ℤ) (u : FreeGroup (Fin 3)) :
    u ∈ relSet m ↔ u = BorromeanGroup.relR ∨ u = BorromeanGroup.relS ∨ u = dehnRel m := by
  simp only [relSet, Set.mem_insert_iff, Set.mem_singleton_iff]

end WhiteheadLinkGroup

/-- The $m$-Whitehead link group
$G_{W_m} = \langle x_0, x_1, x_2 \mid r, s, x_2 [x_1, x_0^{-1}]^m \rangle$ ($m \in \mathbb{Z}$). -/
@[expose] def WhiteheadLinkGroup (m : ℤ) : Type := PresentedGroup (WhiteheadLinkGroup.relSet m)

namespace WhiteheadLinkGroup

lemma whiteheadLinkGroup_def (m : ℤ) : WhiteheadLinkGroup m = PresentedGroup (relSet m) := rfl

/-- Group structure on `PaperLib.KnotTheory.WhiteheadLinkGroup`. -/
instance instGroup (m : ℤ) : Group (WhiteheadLinkGroup m) :=
  inferInstanceAs (Group (PresentedGroup (relSet m)))

/-- Quotient homomorphism $F_3 \to G_{W_m}$. -/
def mk (m : ℤ) : FreeGroup (Fin 3) →* WhiteheadLinkGroup m := PresentedGroup.mk (relSet m)

/-- First meridian generator $a' = \bar{x}_0 \in G_{W_m}$. -/
def a (m : ℤ) : WhiteheadLinkGroup m := PresentedGroup.of (rels := relSet m) 0

lemma a_def (m : ℤ) : a m = PresentedGroup.of (rels := relSet m) 0 := by rw [a]

/-- Second meridian generator $b' = \bar{x}_1 \in G_{W_m}$. -/
def b (m : ℤ) : WhiteheadLinkGroup m := PresentedGroup.of (rels := relSet m) 1

lemma b_def (m : ℤ) : b m = PresentedGroup.of (rels := relSet m) 1 := by rw [b]

/-- Auxiliary Dehn-filled meridian generator $c' = \bar{x}_2 \in G_{W_m}$. -/
def c (m : ℤ) : WhiteheadLinkGroup m := PresentedGroup.of (rels := relSet m) 2

lemma c_def (m : ℤ) : c m = PresentedGroup.of (rels := relSet m) 2 := by rw [c]

@[simp, grind =] lemma mk_of_zero (m : ℤ) : mk m (FreeGroup.of 0) = a m := by rw [mk, a]; rfl

@[simp, grind =] lemma mk_of_one (m : ℤ) : mk m (FreeGroup.of 1) = b m := by rw [mk, b]; rfl

@[simp, grind =] lemma mk_of_two (m : ℤ) : mk m (FreeGroup.of 2) = c m := by rw [mk, c]; rfl

/-- First Borromean commutator relation $[a', [c', (b')^{-1}]] = 1$ in $G_{W_m}$. -/
theorem rel_r (m : ℤ) : ⁅a m, ⁅c m, (b m)⁻¹⁆⁆ = 1 := by
  have h : mk m BorromeanGroup.relR = 1 := PresentedGroup.one_of_mem (rels := relSet m) (by simp)
  simpa [BorromeanGroup.relR_def] using h

/-- Second Borromean commutator relation $[b', [a', (c')^{-1}]] = 1$ in $G_{W_m}$. -/
theorem rel_s (m : ℤ) : ⁅b m, ⁅a m, (c m)⁻¹⁆⁆ = 1 := by
  have h : mk m BorromeanGroup.relS = 1 := PresentedGroup.one_of_mem (rels := relSet m) (by simp)
  simpa [BorromeanGroup.relS_def] using h

/-- Third Wirtinger relation $[c', [b', (a')^{-1}]] = 1$ in $G_{W_m}$. -/
theorem rel_w (m : ℤ) : ⁅c m, ⁅b m, (a m)⁻¹⁆⁆ = 1 :=
  borromean_third_relator_eq_one (rel_r m) (rel_s m)

/-- Dehn-filling relation $c' [b', (a')^{-1}]^m = 1$ in $G_{W_m}$. -/
theorem rel_dehn (m : ℤ) : c m * ⁅b m, (a m)⁻¹⁆ ^ m = 1 := by
  have h : mk m (dehnRel m) = 1 := PresentedGroup.one_of_mem (rels := relSet m) (by simp)
  simpa [dehnRel_def] using h

/-- Elimination formula $c' = [b', (a')^{-1}]^{-m}$ in $G_{W_m}$. -/
theorem c_eq_longitude_zpow_neg (m : ℤ) : c m = ⁅b m, (a m)⁻¹⁆ ^ (-m) := by
  rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left (rel_dehn m)

private lemma lift_rels {G : Type*} [Group G] {m : ℤ} {u v z : G}
    (hr : ⁅u, ⁅z, v⁻¹⁆⁆ = 1) (hs : ⁅v, ⁅u, z⁻¹⁆⁆ = 1) (hd : z * ⁅v, u⁻¹⁆ ^ m = 1)
    (r : FreeGroup (Fin 3)) (hmem : r ∈ relSet m) : FreeGroup.lift ![u, v, z] r = 1 := by
  rcases (mem_relSet_iff m r).mp hmem with rfl | rfl | rfl
  · simpa [BorromeanGroup.relR_def] using hr
  · simpa [BorromeanGroup.relS_def] using hs
  · simpa [dehnRel_def] using hd

/-- Universal lift from `PaperLib.KnotTheory.WhiteheadLinkGroup` to any group $G$. -/
def lift {G : Type*} [Group G] {m : ℤ} (u v z : G)
    (hr : ⁅u, ⁅z, v⁻¹⁆⁆ = 1) (hs : ⁅v, ⁅u, z⁻¹⁆⁆ = 1) (hd : z * ⁅v, u⁻¹⁆ ^ m = 1) :
    WhiteheadLinkGroup m →* G := PresentedGroup.toGroup (rels := relSet m) (lift_rels hr hs hd)

@[simp, grind =] lemma lift_a {G : Type*} [Group G] {m : ℤ} (u v z : G)
    (hr : ⁅u, ⁅z, v⁻¹⁆⁆ = 1) (hs : ⁅v, ⁅u, z⁻¹⁆⁆ = 1) (hd : z * ⁅v, u⁻¹⁆ ^ m = 1) :
    lift u v z hr hs hd (a m) = u :=
  PresentedGroup.toGroup.of (rels := relSet m) (lift_rels hr hs hd) (x := (0 : Fin 3))

@[simp, grind =] lemma lift_b {G : Type*} [Group G] {m : ℤ} (u v z : G)
    (hr : ⁅u, ⁅z, v⁻¹⁆⁆ = 1) (hs : ⁅v, ⁅u, z⁻¹⁆⁆ = 1) (hd : z * ⁅v, u⁻¹⁆ ^ m = 1) :
    lift u v z hr hs hd (b m) = v :=
  PresentedGroup.toGroup.of (rels := relSet m) (lift_rels hr hs hd) (x := (1 : Fin 3))

@[simp, grind =] lemma lift_c {G : Type*} [Group G] {m : ℤ} (u v z : G)
    (hr : ⁅u, ⁅z, v⁻¹⁆⁆ = 1) (hs : ⁅v, ⁅u, z⁻¹⁆⁆ = 1) (hd : z * ⁅v, u⁻¹⁆ ^ m = 1) :
    lift u v z hr hs hd (c m) = z :=
  PresentedGroup.toGroup.of (rels := relSet m) (lift_rels hr hs hd) (x := (2 : Fin 3))

@[ext] lemma hom_ext {G : Type*} [Group G] {m : ℤ} {f g : WhiteheadLinkGroup m →* G}
    (ha : f (a m) = g (a m)) (hb : f (b m) = g (b m)) : f = g := by
  refine PresentedGroup.ext (rels := relSet m) fun i ↦ ?_
  fin_cases i
  · exact ha
  · exact hb
  · change f (c m) = g (c m)
    rw [c_eq_longitude_zpow_neg, map_zpow, map_zpow, map_commutatorElement, map_commutatorElement,
      map_inv, map_inv, ha, hb]

/-- $(1/m)$-Dehn filling quotient homomorphism $\theta_m : G_B \twoheadrightarrow G_{W_m}$. -/
def dehnFillHom (m : ℤ) : BorromeanGroup →* WhiteheadLinkGroup m :=
  BorromeanGroup.lift (a m) (b m) (c m) (rel_r m) (rel_s m)

lemma dehnFillHom_def (m : ℤ) :
    dehnFillHom m = BorromeanGroup.lift (a m) (b m) (c m) (rel_r m) (rel_s m) := by rw [dehnFillHom]

@[simp, grind =] lemma dehnFillHom_a (m : ℤ) : dehnFillHom m BorromeanGroup.a = a m :=
  BorromeanGroup.lift_a ..

@[simp, grind =] lemma dehnFillHom_b (m : ℤ) : dehnFillHom m BorromeanGroup.b = b m :=
  BorromeanGroup.lift_b ..

@[simp, grind =] lemma dehnFillHom_c (m : ℤ) : dehnFillHom m BorromeanGroup.c = c m :=
  BorromeanGroup.lift_c ..

/-- The $(1/m)$-Dehn filling homomorphism $\theta_m : G_B \to G_{W_m}$ is surjective. -/
theorem dehnFillHom_surjective (m : ℤ) : Function.Surjective (dehnFillHom m) := by
  have hcomp : (dehnFillHom m).comp BorromeanGroup.mk = mk m :=
    FreeGroup.ext_hom _ _ fun i ↦ by fin_cases i <;> simp
  intro g
  rcases PresentedGroup.mk_surjective (relSet m) g with ⟨w, rfl⟩
  exact ⟨BorromeanGroup.mk w, DFunLike.congr_fun hcomp w⟩

/-- Single defining relator $[x_0, [[x_1, x_0^{-1}]^{-m}, x_1^{-1}]] \in F_2$ of $G_{W_m}^{(2)}$. -/
def twoGenRel (m : ℤ) : FreeGroup (Fin 2) :=
  ⁅FreeGroup.of (0 : Fin 2),
    ⁅⁅FreeGroup.of (1 : Fin 2), (FreeGroup.of (0 : Fin 2))⁻¹⁆ ^ (-m), (FreeGroup.of (1 : Fin 2))⁻¹⁆⁆

lemma twoGenRel_def (m : ℤ) : twoGenRel m =
    ⁅FreeGroup.of (0 : Fin 2),
      ⁅⁅FreeGroup.of (1 : Fin 2), (FreeGroup.of (0 : Fin 2))⁻¹⁆ ^ (-m),
        (FreeGroup.of (1 : Fin 2))⁻¹⁆⁆ := by rw [twoGenRel]

/-- Two-generator model
$G_{W_m}^{(2)} = \langle x_0, x_1 \mid [x_0, [[x_1, x_0^{-1}]^{-m}, x_1^{-1}]] \rangle$. -/
@[expose] def WhiteheadLinkGroupTwo (m : ℤ) : Type :=
  PresentedGroup ({twoGenRel m} : Set (FreeGroup (Fin 2)))

lemma whiteheadLinkGroupTwo_def (m : ℤ) :
    WhiteheadLinkGroupTwo m = PresentedGroup ({twoGenRel m} : Set (FreeGroup (Fin 2))) := rfl

/-- Group structure on `PaperLib.KnotTheory.WhiteheadLinkGroup.WhiteheadLinkGroupTwo`. -/
instance instGroupWhiteheadLinkGroupTwo (m : ℤ) : Group (WhiteheadLinkGroupTwo m) :=
  inferInstanceAs (Group (PresentedGroup ({twoGenRel m} : Set (FreeGroup (Fin 2)))))

/-- First meridian generator of $G_{W_m}^{(2)}$. -/
def twoGenA (m : ℤ) : WhiteheadLinkGroupTwo m := PresentedGroup.of (rels := {twoGenRel m}) 0

/-- Second meridian generator of $G_{W_m}^{(2)}$. -/
def twoGenB (m : ℤ) : WhiteheadLinkGroupTwo m := PresentedGroup.of (rels := {twoGenRel m}) 1

private lemma second_rel_of_twoGen {G : Type*} [Group G] {m : ℤ} {u v : G}
    (hr : ⁅u, ⁅⁅v, u⁻¹⁆ ^ (-m), v⁻¹⁆⁆ = 1) : ⁅v, ⁅u, (⁅v, u⁻¹⁆ ^ (-m))⁻¹⁆⁆ = 1 := by
  set L := ⁅v, u⁻¹⁆; set z := L ^ (-m)
  have hw_rel : ⁅z, L⁆ = 1 := commutatorElement_eq_one_iff_commute.mpr (Commute.zpow_self L (-m))
  have hid := borromean_relator_product_eq_one u v z
  rw [hr, hw_rel, one_mul, mul_one, mul_inv_cancel, mul_one] at hid
  simpa [mul_assoc] using congr_arg (fun x ↦ (u * z * u⁻¹ * v⁻¹)⁻¹ * x * (u * z * u⁻¹ * v⁻¹)) hid

private lemma fromTwoGen_rels (m : ℤ) (r : FreeGroup (Fin 2)) (hr : r ∈ ({twoGenRel m} : Set _)) :
    FreeGroup.lift ![a m, b m] r = 1 := by
  rcases Set.mem_singleton_iff.mp hr with rfl
  have hc : (⁅b m, (a m)⁻¹⁆ ^ m)⁻¹ = c m := by rw [c_eq_longitude_zpow_neg, zpow_neg]
  simpa [twoGenRel_def, hc] using rel_r m

private def fromTwoGenHom (m : ℤ) : WhiteheadLinkGroupTwo m →* WhiteheadLinkGroup m :=
  PresentedGroup.toGroup (rels := {twoGenRel m}) (fromTwoGen_rels m)

/-- Defining relation $[a'', [[b'', (a'')^{-1}]^{-m}, (b'')^{-1}]] = 1$ in $G_{W_m}^{(2)}$. -/
theorem twoGen_rel (m : ℤ) :
    ⁅twoGenA m, ⁅⁅twoGenB m, (twoGenA m)⁻¹⁆ ^ (-m), (twoGenB m)⁻¹⁆⁆ = 1 := by
  let q : FreeGroup (Fin 2) →* WhiteheadLinkGroupTwo m := PresentedGroup.mk {twoGenRel m}
  have h1 : q (twoGenRel m) = 1 := PresentedGroup.one_of_mem (rels := {twoGenRel m}) rfl
  rw [twoGenRel_def, map_commutatorElement, map_commutatorElement, map_zpow,
    map_commutatorElement, map_inv, map_inv] at h1
  exact h1

private def toTwoGenHom (m : ℤ) : WhiteheadLinkGroup m →* WhiteheadLinkGroupTwo m :=
  lift (twoGenA m) (twoGenB m) (⁅twoGenB m, (twoGenA m)⁻¹⁆ ^ (-m))
    (twoGen_rel m) (second_rel_of_twoGen (twoGen_rel m)) (by rw [zpow_neg, inv_mul_cancel])

/-- Canonical group isomorphism $G_{W_m} \xrightarrow{\sim} G_{W_m}^{(2)}$. -/
def twoGenEquiv (m : ℤ) : WhiteheadLinkGroup m ≃* WhiteheadLinkGroupTwo m :=
  MonoidHom.toMulEquiv (toTwoGenHom m) (fromTwoGenHom m)
    (by
      ext
      · exact PresentedGroup.toGroup.of (rels := {twoGenRel m}) (fromTwoGen_rels m) (x := 0)
      · exact PresentedGroup.toGroup.of (rels := {twoGenRel m}) (fromTwoGen_rels m) (x := 1))
    (PresentedGroup.ext (rels := {twoGenRel m}) fun i ↦ by
      fin_cases i
      · change toTwoGenHom m (fromTwoGenHom m (twoGenA m)) = twoGenA m
        rw [show fromTwoGenHom m (twoGenA m) = a m from
          PresentedGroup.toGroup.of (rels := {twoGenRel m}) (fromTwoGen_rels m) (x := 0)]
        simp [toTwoGenHom]
      · change toTwoGenHom m (fromTwoGenHom m (twoGenB m)) = twoGenB m
        rw [show fromTwoGenHom m (twoGenB m) = b m from
          PresentedGroup.toGroup.of (rels := {twoGenRel m}) (fromTwoGen_rels m) (x := 1)]
        simp [toTwoGenHom])

@[simp, grind =] lemma twoGenEquiv_a (m : ℤ) : twoGenEquiv m (a m) = twoGenA m := by
  simp [twoGenEquiv, toTwoGenHom]

@[simp, grind =] lemma twoGenEquiv_b (m : ℤ) : twoGenEquiv m (b m) = twoGenB m := by
  simp [twoGenEquiv, toTwoGenHom]

@[simp, grind =] lemma twoGenEquiv_c (m : ℤ) :
    twoGenEquiv m (c m) = ⁅twoGenB m, (twoGenA m)⁻¹⁆ ^ (-m) := by simp [twoGenEquiv, toTwoGenHom]

@[simp, grind =] lemma twoGenEquiv_symm_twoGenA (m : ℤ) :
    (twoGenEquiv m).symm (twoGenA m) = a m :=
  PresentedGroup.toGroup.of (rels := {twoGenRel m}) (fromTwoGen_rels m) (x := 0)

@[simp, grind =] lemma twoGenEquiv_symm_twoGenB (m : ℤ) :
    (twoGenEquiv m).symm (twoGenB m) = b m :=
  PresentedGroup.toGroup.of (rels := {twoGenRel m}) (fromTwoGen_rels m) (x := 1)

private def toMultFinTwo (m : ℤ) : WhiteheadLinkGroup m →* Multiplicative (Fin 2 → ℤ) :=
  lift (Multiplicative.ofAdd (Pi.single 0 1)) (Multiplicative.ofAdd (Pi.single 1 1)) 1
    (Commute.all _ _).commutator_eq (Commute.all _ _).commutator_eq
    (by rw [(Commute.all _ _).commutator_eq, one_zpow, mul_one])

private def prodToAbelianization (m : ℤ) :
    Multiplicative (Fin 2 → ℤ) →* Group.Abelianization (WhiteheadLinkGroup m) where
  toFun v := (Group.Abelianization.of (a m)) ^ (Multiplicative.toAdd v 0) *
    (Group.Abelianization.of (b m)) ^ (Multiplicative.toAdd v 1)
  map_one' := by simp
  map_mul' u v := by simp only [toAdd_mul, Pi.add_apply, zpow_add]; rw [mul_mul_mul_comm]

/-- Canonical abelianization isomorphism
$G_{W_m}^{\mathrm{ab}} \simeq \mathrm{Multiplicative}(\mathrm{Fin}\,2 \to \mathbb{Z})$. -/
def abelianizationEquiv (m : ℤ) :
    Group.Abelianization (WhiteheadLinkGroup m) ≃* Multiplicative (Fin 2 → ℤ) :=
  MonoidHom.toMulEquiv (Group.Abelianization.lift (toMultFinTwo m)) (prodToAbelianization m)
    (by apply Group.Abelianization.hom_ext; ext <;> simp [toMultFinTwo, prodToAbelianization])
    (MonoidHom.ext fun v ↦ Multiplicative.toAdd.injective (funext fun i ↦ by
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply, prodToAbelianization, toMultFinTwo,
        MonoidHom.coe_mk, OneHom.coe_mk, map_mul, map_zpow, Group.Abelianization.lift_apply_of,
        lift_a, lift_b, toAdd_mul, toAdd_zpow, toAdd_ofAdd, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      fin_cases i <;> simp))

@[simp, grind =] lemma abelianizationEquiv_of_a (m : ℤ) :
    abelianizationEquiv m (Group.Abelianization.of (a m)) =
      Multiplicative.ofAdd (Pi.single 0 1) := by
  simp [abelianizationEquiv, toMultFinTwo]

@[simp, grind =] lemma abelianizationEquiv_of_b (m : ℤ) :
    abelianizationEquiv m (Group.Abelianization.of (b m)) =
      Multiplicative.ofAdd (Pi.single 1 1) := by
  simp [abelianizationEquiv, toMultFinTwo]

@[simp, grind =] lemma abelianizationEquiv_of_c (m : ℤ) :
    abelianizationEquiv m (Group.Abelianization.of (c m)) = 1 := by
  rw [c_eq_longitude_zpow_neg, map_zpow, map_zpow, map_commutatorElement, map_commutatorElement,
    (Commute.all _ _).commutator_eq, one_zpow]

@[simp, grind =] lemma abelianizationEquiv_symm_ofAdd (m : ℤ) (v : Fin 2 → ℤ) :
    (abelianizationEquiv m).symm (Multiplicative.ofAdd v) =
      (Group.Abelianization.of (a m)) ^ (v 0) * (Group.Abelianization.of (b m)) ^ (v 1) := by
  rw [abelianizationEquiv]; rfl

private lemma heisenberg_center_zpow (c₀ k : ℤ) :
    (⟨0, 0, c₀⟩ : TauCeti.HeisenbergGroup ℤ) ^ k = ⟨0, 0, k * c₀⟩ := by
  let f : Multiplicative ℤ →* TauCeti.HeisenbergGroup ℤ :=
    { toFun := fun n ↦ ⟨0, 0, Multiplicative.toAdd n * c₀⟩
      map_one' := by ext <;> simp
      map_mul' := fun u v ↦ by ext <;> simp [add_mul] }
  simpa [f] using (f.map_zpow (Multiplicative.ofAdd (1 : ℤ)) k).symm

/-- Integer Heisenberg representation $\rho_m : G_{W_m} \to H_3(\mathbb{Z})$ sending
$(a', b', c')$ to $(1, 0, 0)$, $(0, 1, 0)$, and $(0, 0, -m)$. -/
def heisenbergRep (m : ℤ) : WhiteheadLinkGroup m →* TauCeti.HeisenbergGroup ℤ :=
  lift ⟨1, 0, 0⟩ ⟨0, 1, 0⟩ ⟨0, 0, -m⟩
    (by rw [TauCeti.HeisenbergGroup.commutatorElement_eq,
          TauCeti.HeisenbergGroup.commutatorElement_eq]; ext <;> simp)
    (by rw [TauCeti.HeisenbergGroup.commutatorElement_eq,
          TauCeti.HeisenbergGroup.commutatorElement_eq]; ext <;> simp)
    (by
      have hL : ⁅(⟨0, 1, 0⟩ : TauCeti.HeisenbergGroup ℤ),
          (⟨1, 0, 0⟩ : TauCeti.HeisenbergGroup ℤ)⁻¹⁆ = ⟨0, 0, 1⟩ := by
        rw [TauCeti.HeisenbergGroup.commutatorElement_eq]; ext <;> simp
      rw [hL, heisenberg_center_zpow, mul_one]; ext <;> simp)

@[simp, grind =] lemma heisenbergRep_a (m : ℤ) : heisenbergRep m (a m) = ⟨1, 0, 0⟩ := lift_a ..

@[simp, grind =] lemma heisenbergRep_b (m : ℤ) : heisenbergRep m (b m) = ⟨0, 1, 0⟩ := lift_b ..

@[simp, grind =] lemma heisenbergRep_c (m : ℤ) : heisenbergRep m (c m) = ⟨0, 0, -m⟩ := lift_c ..

/-- Under `heisenbergRep`, $[b', (a')^{-1}]^k$ maps to $(0, 0, k) \in H_3(\mathbb{Z})$. -/
theorem heisenbergRep_longitude_zpow (m k : ℤ) :
    heisenbergRep m (⁅b m, (a m)⁻¹⁆ ^ k) = ⟨0, 0, k⟩ := by
  have hL : heisenbergRep m ⁅b m, (a m)⁻¹⁆ = ⟨0, 0, 1⟩ := by
    rw [map_commutatorElement, map_inv, heisenbergRep_b, heisenbergRep_a,
      TauCeti.HeisenbergGroup.commutatorElement_eq]; ext <;> simp
  rw [map_zpow, hL, heisenberg_center_zpow, mul_one]

/-- Under `heisenbergRep`, $(c')^k$ maps to $(0, 0, -k m) \in H_3(\mathbb{Z})$. -/
theorem heisenbergRep_c_zpow (m k : ℤ) : heisenbergRep m (c m ^ k) = ⟨0, 0, -(k * m)⟩ := by
  rw [map_zpow, heisenbergRep_c, heisenberg_center_zpow, mul_neg]

/-- The meridian $a' \in G_{W_m}$ has infinite order for every $m \in \mathbb{Z}$. -/
theorem not_isOfFinOrder_a (m : ℤ) : ¬ IsOfFinOrder (a m) :=
  not_isOfFinOrder_of_zpow_ne_one fun _ hk h ↦
    hk (by simpa [toMultFinTwo] using
      congr_arg (fun g ↦ Multiplicative.toAdd (toMultFinTwo m g) 0) h)

/-- The meridian $b' \in G_{W_m}$ has infinite order for every $m \in \mathbb{Z}$. -/
theorem not_isOfFinOrder_b (m : ℤ) : ¬ IsOfFinOrder (b m) :=
  not_isOfFinOrder_of_zpow_ne_one fun _ hk h ↦
    hk (by simpa [toMultFinTwo] using
      congr_arg (fun g ↦ Multiplicative.toAdd (toMultFinTwo m g) 1) h)

/-- The longitude commutator $[b', (a')^{-1}] \in G_{W_m}$ has infinite order for all $m \in
\mathbb{Z}$. -/
theorem not_isOfFinOrder_longitude (m : ℤ) : ¬ IsOfFinOrder ⁅b m, (a m)⁻¹⁆ :=
  not_isOfFinOrder_of_zpow_ne_one fun _ hk h ↦ by
    have h1 := congr_arg (fun g ↦ (heisenbergRep m g).z) h
    rw [heisenbergRep_longitude_zpow, map_one, TauCeti.HeisenbergGroup.one_z] at h1; exact hk h1

/-- Whenever $m \neq 0$, the meridian $c' = [b', (a')^{-1}]^{-m} \in G_{W_m}$ has infinite order. -/
theorem not_isOfFinOrder_c {m : ℤ} (hm : m ≠ 0) : ¬ IsOfFinOrder (c m) :=
  not_isOfFinOrder_of_zpow_ne_one fun _ hk h ↦ by
    have h1 := congr_arg (fun g ↦ (heisenbergRep m g).z) h
    rw [heisenbergRep_c_zpow, map_one, TauCeti.HeisenbergGroup.one_z, neg_eq_zero,
      mul_eq_zero] at h1
    exact h1.elim hk hm

/-- `PaperLib.KnotTheory.WhiteheadLinkGroup` is nontrivial for every $m \in \mathbb{Z}$. -/
instance instNontrivial (m : ℤ) : Nontrivial (WhiteheadLinkGroup m) :=
  ⟨⟨a m, 1, fun h ↦
    not_isOfFinOrder_a m (h ▸ isOfFinOrder_iff_pow_eq_one.mpr ⟨1, Nat.one_pos, one_pow 1⟩)⟩⟩

end WhiteheadLinkGroup

namespace BorromeanGroup

/-- The meridian $a \in G_B$ has infinite order. -/
theorem not_isOfFinOrder_a : ¬ IsOfFinOrder a :=
  not_isOfFinOrder_of_hom (WhiteheadLinkGroup.dehnFillHom 0) (by
    simpa using WhiteheadLinkGroup.not_isOfFinOrder_a 0)

/-- The meridian $b \in G_B$ has infinite order. -/
theorem not_isOfFinOrder_b : ¬ IsOfFinOrder b :=
  not_isOfFinOrder_of_hom (WhiteheadLinkGroup.dehnFillHom 0) (by
    simpa using WhiteheadLinkGroup.not_isOfFinOrder_b 0)

/-- The meridian $c \in G_B$ has infinite order. -/
theorem not_isOfFinOrder_c : ¬ IsOfFinOrder c :=
  not_isOfFinOrder_of_hom rotEquiv.toMonoidHom (by simpa using not_isOfFinOrder_a)

/-- The meridian-longitude commutator $[b, a^{-1}] \in G_B$ has infinite order. -/
theorem not_isOfFinOrder_commutator_b_a_inv : ¬ IsOfFinOrder ⁅b, a⁻¹⁆ :=
  not_isOfFinOrder_of_hom (WhiteheadLinkGroup.dehnFillHom 0) (by
    simpa using WhiteheadLinkGroup.not_isOfFinOrder_longitude 0)

/-- The meridian-longitude commutator $[c, b^{-1}] \in G_B$ has infinite order. -/
theorem not_isOfFinOrder_commutator_c_b_inv : ¬ IsOfFinOrder ⁅c, b⁻¹⁆ :=
  not_isOfFinOrder_of_hom rotEquiv.symm.toMonoidHom (by
    simpa using not_isOfFinOrder_commutator_b_a_inv)

/-- The meridian-longitude commutator $[a, c^{-1}] \in G_B$ has infinite order. -/
theorem not_isOfFinOrder_commutator_a_c_inv : ¬ IsOfFinOrder ⁅a, c⁻¹⁆ :=
  not_isOfFinOrder_of_hom rotEquiv.toMonoidHom (by
    simpa using not_isOfFinOrder_commutator_b_a_inv)

/-- `PaperLib.KnotTheory.BorromeanGroup` is nontrivial. -/
instance instNontrivial : Nontrivial BorromeanGroup :=
  ⟨⟨a, 1, fun h ↦
    not_isOfFinOrder_a (h ▸ isOfFinOrder_iff_pow_eq_one.mpr ⟨1, Nat.one_pos, one_pow 1⟩)⟩⟩

end BorromeanGroup

end PaperLib.KnotTheory
