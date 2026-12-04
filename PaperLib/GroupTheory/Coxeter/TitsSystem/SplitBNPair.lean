module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.Sylow
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.TitsSystem

import TauCeti.GroupTheory.DoubleCoset.Orbits
import TauCeti.GroupTheory.TitsSystem.Parabolic.Normalizer
import TauCeti.LinearAlgebra.Matrix.UnitriangularP

/-!
# Split $(B, N)$-Pairs, Bruhat Conjugate Intersections, and Sylow Subgroups

This module develops Borel unipotent complements and split $(B, N)$-pairs on `TauCeti.TitsSystem`:

- **Bruhat bijection and torus subgroup**: `PaperLib.TitsSystem.bruhatDoubleCosetEquiv`
  ($W \simeq B \backslash G / B$) and `PaperLib.TitsSystem.torusSubgroup` ($T = B \cap N \le G$).
- **$p$-torsion-freeness**: `PaperLib.forall_pow_eq_one_iff_coprime_card` and
  `PaperLib.eq_one_of_pow_pow_eq_one`.
- **Borel unipotent complements**: `PaperLib.TitsSystem.HasUnipotentComplement` ($U \trianglelefteq
  B$, $T \sqcup U = B$, $T \cap U = 1$), `HasUnipotentComplement.quotientUMulEquivTorus`
  ($B / U \simeq T$), `HasUnipotentComplement.torusProj` ($B \to T$), and $N_G(U) = B$.
- **Split $(B, N)$-pairs**: `PaperLib.TitsSystem.IsSplit`, Borel conjugate intersections
  $U \cap n B n^{-1} = U \cap n U n^{-1}$, $B \cap n B n^{-1} = T \cdot (U \cap n U n^{-1})$, and
  $[U : U \cap n U n^{-1}] = [B : B \cap n B n^{-1}]$, Steinberg congruence
  $[G : B] \equiv 1 \pmod{p}$, and Sylow $p$-subgroup `PaperLib.TitsSystem.IsSplit.sylow`.
- **General linear realization and witnesses**: `PaperLib.hasUnipotentComplement_glTitsSystem`,
  `PaperLib.isSplit_glTitsSystem`, and $\mathrm{GL}_2(\mathbb{Z}/3\mathbb{Z})$ witnesses including
  $2$-torsion failure (`PaperLib.not_forall_pow_two_eq_one_glTitsSystem_zmod3`,
  `PaperLib.not_isSplit_glTitsSystem_zmod3_two`).

## Main declarations

- `PaperLib.eq_one_of_pow_pow_eq_one`, `PaperLib.forall_pow_eq_one_iff_coprime_card`.
- `PaperLib.TitsSystem.bruhatDoubleCosetEquiv`, `PaperLib.TitsSystem.torusSubgroup`.
- `PaperLib.TitsSystem.HasUnipotentComplement`,
  `PaperLib.TitsSystem.HasUnipotentComplement.quotientUMulEquivTorus`,
  `PaperLib.TitsSystem.HasUnipotentComplement.torusProj`,
  `PaperLib.TitsSystem.HasUnipotentComplement.natCard_subgroupB`,
  `PaperLib.TitsSystem.HasUnipotentComplement.normalizer_eq_subgroupB`.
- `PaperLib.TitsSystem.IsSplit`, `PaperLib.TitsSystem.IsSplit.hasUnipotentComplement`,
  `PaperLib.TitsSystem.IsSplit.u_inf_conj_subgroupB_eq`,
  `PaperLib.TitsSystem.IsSplit.subgroupB_inf_conj_subgroupB_eq`,
  `PaperLib.TitsSystem.IsSplit.relIndex_u_inf_conj_eq`.
- `PaperLib.TitsSystem.bruhatCellIndex`, `PaperLib.TitsSystem.sum_bruhatCellIndex`,
  `PaperLib.TitsSystem.IsSplit.index_subgroupB_modEq_one`, `PaperLib.TitsSystem.IsSplit.sylow`.
- `PaperLib.hasUnipotentComplement_glTitsSystem`, `PaperLib.isSplit_glTitsSystem`,
  `PaperLib.not_forall_pow_two_eq_one_glTitsSystem_zmod3`,
  `PaperLib.not_isSplit_glTitsSystem_zmod3_two`.

## References

- N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Springer-Verlag, Berlin, 2002
  (ISBN 3-540-42650-7), Ch. IV, §2.
- R. W. Carter, *Finite Groups of Lie Type: Conjugacy Classes and Complex Characters*,
  John Wiley & Sons, 1993.
- J. Tits, *Buildings of Spherical Type and Finite BN-Pairs*, Lecture Notes in Mathematics 386,
  Springer, 1974 (DOI 10.1007/bfb0057391).
- R. Steinberg, *Lectures on Chevalley Groups*, University Lecture Series 66,
  Amer. Math. Soc., 2016 (DOI 10.1090/ulect/066).
-/

public section

open scoped Pointwise

namespace PaperLib

open TauCeti

section PTorsionFree

/-- In any monoid where $x^p = 1 \implies x = 1$, every element killed by a prime-power-shaped
exponent $p^k$ is trivial. -/
theorem eq_one_of_pow_pow_eq_one {H : Type*} [Monoid H] {p : ℕ}
    (h : ∀ x : H, x ^ p = 1 → x = 1) (x : H) (k : ℕ) (hx : x ^ p ^ k = 1) : x = 1 := by
  induction k generalizing x with
  | zero => simpa only [pow_zero, pow_one] using hx
  | succ k ih =>
    rw [pow_succ, pow_mul] at hx
    exact ih (x := x) (h (x ^ p ^ k) hx)

/-- For a finite group $H$ and a prime $p$, absence of nontrivial $p$-torsion is equivalent to
coprimality $\gcd(p, \lvert H \rvert) = 1$. -/
theorem forall_pow_eq_one_iff_coprime_card {H : Type*} [Group H] [Finite H] {p : ℕ}
    (hp : p.Prime) : (∀ x : H, x ^ p = 1 → x = 1) ↔ p.Coprime (Nat.card H) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [hp.coprime_iff_not_dvd]
  refine ⟨fun h hdvd ↦ ?_, fun hndvd x hxp ↦ ?_⟩
  · obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) p hdvd
    have hx1 : x = 1 := h x (by rw [← hx, pow_orderOf_eq_one])
    rw [hx1, orderOf_one] at hx
    exact hp.ne_one hx.symm
  · exact orderOf_eq_one_iff.mp <|
      Nat.eq_one_of_dvd_coprimes (hp.coprime_iff_not_dvd.mpr hndvd)
        (orderOf_dvd_of_pow_eq_one hxp) (orderOf_dvd_natCard x)

end PTorsionFree

namespace TitsSystem

private lemma mem_conj_smul_iff {G : Type*} [Group G] {H : Subgroup G} {g x : G} :
    x ∈ MulAut.conj g • H ↔ g⁻¹ * x * g ∈ H := by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, MulAut.smul_def,
    MulAut.conj_apply, inv_inv]

private lemma conj_smul_sup {G : Type*} [Group G] (g : G) (H K : Subgroup G) :
    MulAut.conj g • (H ⊔ K) = (MulAut.conj g • H) ⊔ (MulAut.conj g • K) := by
  refine le_antisymm ?_ (sup_le
    (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr le_sup_left)
    (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr le_sup_right))
  have hle : H ⊔ K ≤ (MulAut.conj g)⁻¹ • ((MulAut.conj g • H) ⊔ (MulAut.conj g • K)) := by
    refine sup_le ?_ ?_
    · simpa only [inv_smul_smul] using (Subgroup.pointwise_smul_le_pointwise_smul_iff
        (a := (MulAut.conj g)⁻¹)).mpr (le_sup_left : MulAut.conj g • H ≤ _)
    · simpa only [inv_smul_smul] using (Subgroup.pointwise_smul_le_pointwise_smul_iff
        (a := (MulAut.conj g)⁻¹)).mpr (le_sup_right : MulAut.conj g • K ≤ _)
  simpa only [smul_inv_smul] using
    (Subgroup.pointwise_smul_le_pointwise_smul_iff (a := MulAut.conj g)).mpr hle

private lemma conj_smul_eq_self_iff_mem_normalizer {G : Type*} [Group G] {H : Subgroup G}
    {g : G} : MulAut.conj g • H = H ↔ g ∈ Subgroup.normalizer (H : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  refine ⟨fun h x ↦ ?_, fun hg ↦ ?_⟩
  · have hinv : MulAut.conj g⁻¹ • H = H := by rw [map_inv, inv_smul_eq_iff, h]
    have hx := SetLike.ext_iff.mp hinv x
    rwa [mem_conj_smul_iff, inv_inv, iff_comm] at hx
  · ext x
    rw [mem_conj_smul_iff]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hmem := (hg (g⁻¹ * x * g)).mp hx
      exact (by group : g * (g⁻¹ * x * g) * g⁻¹ = x) ▸ hmem
    · have hinv := Subgroup.mem_normalizer_iff.mp (inv_mem (Subgroup.mem_normalizer_iff.mpr hg)) x
      simpa only [inv_inv] using hinv.mp hx

section BruhatAndTorus

variable {G : Type*} [Group G]

/-- The Bruhat decomposition as a canonical bijection from the Weyl group $W = N / (B \cap N)$ to
the double-coset quotient $B \backslash G / B$, sending the class of $n \in N$ to $B n B$. -/
noncomputable def bruhatDoubleCosetEquiv (T : TitsSystem G) :
    T.WeylGroup ≃ DoubleCoset.Quotient (T.subgroupB : Set G) T.subgroupB :=
  Equiv.ofBijective
    (fun w ↦ Quotient.liftOn' w
      (fun n : T.subgroupN ↦ DoubleCoset.mk T.subgroupB T.subgroupB (n : G))
      fun n m h ↦ by
        have hmk : (QuotientGroup.mk n : T.WeylGroup) = QuotientGroup.mk m := Quotient.sound h
        exact DoubleCoset.mk_eq_of_doubleCoset_eq
          (by rw [← T.bruhatCell_mk, ← T.bruhatCell_mk, hmk]))
    ⟨fun w₁ w₂ h ↦ by
      obtain ⟨n₁, rfl⟩ := QuotientGroup.mk_surjective w₁
      obtain ⟨n₂, rfl⟩ := QuotientGroup.mk_surjective w₂
      have hn₁ : (n₁ : G) ∈ T.bruhatCell (QuotientGroup.mk n₂) := by
        rwa [T.bruhatCell_mk, ← doubleCosetMk_eq_mk_iff_mem]
      have hn₁' : (n₁ : G) ∈ T.bruhatCell (QuotientGroup.mk n₁) := by
        rw [T.bruhatCell_mk]; exact DoubleCoset.mem_doubleCoset_self T.subgroupB T.subgroupB _
      exact T.bruhatCell_injective
        ((T.bruhatCell_eq_doubleCoset hn₁').trans (T.bruhatCell_eq_doubleCoset hn₁).symm),
     fun q ↦ by
      obtain ⟨w, hw, _⟩ := T.existsUnique_mem_bruhatCell q.out
      obtain ⟨n, rfl, hn⟩ := T.mem_bruhatCell_iff.mp hw
      exact ⟨QuotientGroup.mk n,
        (DoubleCoset.mk_eq_of_doubleCoset_eq (DoubleCoset.doubleCoset_eq_of_mem hn).symm).trans
          (DoubleCoset.out_eq' q)⟩⟩

/-- Evaluation of `bruhatDoubleCosetEquiv` on the Weyl class of `n : T.subgroupN`. -/
@[simp]
theorem bruhatDoubleCosetEquiv_mk (T : TitsSystem G) (n : T.subgroupN) :
    bruhatDoubleCosetEquiv T (QuotientGroup.mk n) =
      DoubleCoset.mk T.subgroupB T.subgroupB (n : G) := (rfl)

/-- If $g \in B w B$, then `bruhatDoubleCosetEquiv` sends $w$ to the double coset $B g B$. -/
theorem bruhatDoubleCosetEquiv_apply_of_mem_bruhatCell {T : TitsSystem G} {w : T.WeylGroup}
    {g : G} (hg : g ∈ T.bruhatCell w) :
    bruhatDoubleCosetEquiv T w = DoubleCoset.mk T.subgroupB T.subgroupB g := by
  obtain ⟨n, rfl, hn⟩ := T.mem_bruhatCell_iff.mp hg
  rw [bruhatDoubleCosetEquiv_mk]
  exact DoubleCoset.mk_eq_of_doubleCoset_eq (DoubleCoset.doubleCoset_eq_of_mem hn).symm

/-- `bruhatDoubleCosetEquiv` sends `1 : T.WeylGroup` to the identity double coset
$B \cdot 1 \cdot B$. -/
@[simp]
theorem bruhatDoubleCosetEquiv_one (T : TitsSystem G) :
    bruhatDoubleCosetEquiv T 1 = DoubleCoset.mk T.subgroupB T.subgroupB 1 :=
  bruhatDoubleCosetEquiv_apply_of_mem_bruhatCell (by simp)

/-- The inverse of `bruhatDoubleCosetEquiv` sends the double coset of $g \in B w B$ back to $w$. -/
theorem bruhatDoubleCosetEquiv_symm_mk_of_mem_bruhatCell {T : TitsSystem G} {w : T.WeylGroup}
    {g : G} (hg : g ∈ T.bruhatCell w) :
    (bruhatDoubleCosetEquiv T).symm (DoubleCoset.mk T.subgroupB T.subgroupB g) = w :=
  (bruhatDoubleCosetEquiv T).symm_apply_eq.mpr
    (bruhatDoubleCosetEquiv_apply_of_mem_bruhatCell hg).symm

/-- The inverse of `bruhatDoubleCosetEquiv` sends the double coset of `n : T.subgroupN` to its
Weyl class. -/
@[simp]
theorem bruhatDoubleCosetEquiv_symm_mk_coe (T : TitsSystem G) (n : T.subgroupN) :
    (bruhatDoubleCosetEquiv T).symm (DoubleCoset.mk T.subgroupB T.subgroupB (n : G)) =
      QuotientGroup.mk n :=
  (bruhatDoubleCosetEquiv T).symm_apply_eq.mpr (bruhatDoubleCosetEquiv_mk T n).symm

/-- The inverse of `bruhatDoubleCosetEquiv` sends the identity double coset to `1 : T.WeylGroup`. -/
@[simp]
theorem bruhatDoubleCosetEquiv_symm_mk_one (T : TitsSystem G) :
    (bruhatDoubleCosetEquiv T).symm (DoubleCoset.mk T.subgroupB T.subgroupB 1) = 1 :=
  (bruhatDoubleCosetEquiv T).symm_apply_eq.mpr (bruhatDoubleCosetEquiv_one T).symm

/-- Every `g : G` belongs to the Bruhat cell indexed by
`(bruhatDoubleCosetEquiv T).symm (DoubleCoset.mk T.subgroupB T.subgroupB g)`. -/
@[simp]
theorem mem_bruhatCell_bruhatDoubleCosetEquiv_symm_mk (T : TitsSystem G) (g : G) :
    g ∈ T.bruhatCell
      ((bruhatDoubleCosetEquiv T).symm (DoubleCoset.mk T.subgroupB T.subgroupB g)) := by
  obtain ⟨w, hw, _⟩ := T.existsUnique_mem_bruhatCell g
  rwa [bruhatDoubleCosetEquiv_symm_mk_of_mem_bruhatCell hw]

/-- The underlying set of the double coset `bruhatDoubleCosetEquiv T w` is `T.bruhatCell w`. -/
@[simp]
theorem quotToDoubleCoset_bruhatDoubleCosetEquiv (T : TitsSystem G) (w : T.WeylGroup) :
    DoubleCoset.quotToDoubleCoset T.subgroupB T.subgroupB (bruhatDoubleCosetEquiv T w) =
      T.bruhatCell w := by
  ext g
  rw [DoubleCoset.mem_quotToDoubleCoset_iff, ← (bruhatDoubleCosetEquiv T).symm_apply_eq]
  exact ⟨fun h ↦ h ▸ mem_bruhatCell_bruhatDoubleCosetEquiv_symm_mk T g,
    bruhatDoubleCosetEquiv_symm_mk_of_mem_bruhatCell⟩

/-- The torus subgroup $B \cap N$ of a Tits system as a subgroup of the ambient group $G$. -/
def torusSubgroup (T : TitsSystem G) : Subgroup G := T.subgroupB ⊓ T.subgroupN

/-- Definitional equality for `PaperLib.TitsSystem.torusSubgroup`. -/
lemma torusSubgroup_def (T : TitsSystem G) : torusSubgroup T = T.subgroupB ⊓ T.subgroupN := (rfl)

/-- Membership criterion for `PaperLib.TitsSystem.torusSubgroup`. -/
@[simp, grind =]
theorem mem_torusSubgroup_iff {T : TitsSystem G} {g : G} :
    g ∈ torusSubgroup T ↔ g ∈ T.subgroupB ∧ g ∈ T.subgroupN := Iff.rfl

/-- The torus subgroup $B \cap N$ is contained in $B$. -/
theorem torusSubgroup_le_subgroupB (T : TitsSystem G) : torusSubgroup T ≤ T.subgroupB := inf_le_left

/-- The torus subgroup $B \cap N$ is contained in $N$. -/
theorem torusSubgroup_le_subgroupN (T : TitsSystem G) : torusSubgroup T ≤ T.subgroupN :=
  inf_le_right

/-- Restricting `torusSubgroup T` to `T.subgroupN` recovers `T.intersection`. -/
@[simp]
theorem torusSubgroup_subgroupOf_subgroupN (T : TitsSystem G) :
    (torusSubgroup T).subgroupOf T.subgroupN = T.intersection := by
  ext n; rw [Subgroup.mem_subgroupOf, mem_torusSubgroup_iff, T.mem_intersection]
  exact and_iff_left n.2

/-- Conjugation by an element $n \in N$ preserves membership in the torus subgroup $B \cap N$. -/
theorem conj_mem_torusSubgroup {T : TitsSystem G} (n : T.subgroupN) {t : G}
    (ht : t ∈ torusSubgroup T) : (n : G) * t * (n : G)⁻¹ ∈ torusSubgroup T := by
  rw [mem_torusSubgroup_iff] at ht ⊢
  have hconj : n * ⟨t, ht.2⟩ * n⁻¹ ∈ T.intersection :=
    T.intersectionNormal.conj_mem ⟨t, ht.2⟩ ((T.mem_intersection ⟨t, ht.2⟩).mpr ht.1) n
  exact ⟨(T.mem_intersection (n * ⟨t, ht.2⟩ * n⁻¹)).mp hconj,
    mul_mem (mul_mem n.2 ht.2) (inv_mem n.2)⟩

/-- Inverse conjugation by an element $n \in N$ preserves membership in the torus subgroup
$B \cap N$. -/
theorem inv_conj_mem_torusSubgroup {T : TitsSystem G} (n : T.subgroupN) {t : G}
    (ht : t ∈ torusSubgroup T) : (n : G)⁻¹ * t * (n : G) ∈ torusSubgroup T := by
  simpa only [Subgroup.coe_inv, inv_inv] using conj_mem_torusSubgroup n⁻¹ ht

/-- Every element $n \in N$ normalizes the ambient torus subgroup $B \cap N$ under conjugation. -/
@[simp]
theorem conj_smul_torusSubgroup (T : TitsSystem G) (n : T.subgroupN) :
    MulAut.conj (n : G) • torusSubgroup T = torusSubgroup T := by
  ext g; rw [mem_conj_smul_iff]
  refine ⟨fun h ↦ ?_, inv_conj_mem_torusSubgroup n⟩
  exact (by group : (n : G) * ((n : G)⁻¹ * g * (n : G)) * (n : G)⁻¹ = g) ▸
    conj_mem_torusSubgroup n h

end BruhatAndTorus

section UnipotentComplement

variable {G : Type*} [Group G]

/-- A subgroup $U \le G$ is a **unipotent complement** (or Borel semidirect complement) to the
torus $T = B \cap N$ of a Tits system $(B, N)$ in $G$ if $U$ is normal in $B$, $T \sqcup U = B$,
and $T \cap U = 1$. -/
def HasUnipotentComplement (T : TitsSystem G) (U : Subgroup G) : Prop :=
  U ≤ T.subgroupB ∧ (U.subgroupOf T.subgroupB).Normal ∧
    torusSubgroup T ⊔ U = T.subgroupB ∧ torusSubgroup T ⊓ U = ⊥

/-- Definitional equality for `PaperLib.TitsSystem.HasUnipotentComplement`. -/
lemma hasUnipotentComplement_def (T : TitsSystem G) (U : Subgroup G) :
    HasUnipotentComplement T U =
      (U ≤ T.subgroupB ∧ (U.subgroupOf T.subgroupB).Normal ∧
        torusSubgroup T ⊔ U = T.subgroupB ∧ torusSubgroup T ⊓ U = ⊥) := (rfl)

/-- Unfolding characterization of `PaperLib.TitsSystem.HasUnipotentComplement` in terms of
containment and normality of $U$ in $B$ together with $T \sqcup U = B$ and $T \cap U = 1$. -/
@[grind =]
theorem hasUnipotentComplement_iff {T : TitsSystem G} {U : Subgroup G} :
    HasUnipotentComplement T U ↔
      U ≤ T.subgroupB ∧ (U.subgroupOf T.subgroupB).Normal ∧
        torusSubgroup T ⊔ U = T.subgroupB ∧ torusSubgroup T ⊓ U = ⊥ := Iff.rfl

namespace HasUnipotentComplement

variable {T : TitsSystem G} {U : Subgroup G}

/-- A unipotent complement $U$ to $T = B \cap N$ in $B$ is contained in $B$. -/
theorem le_subgroupB (hU : HasUnipotentComplement T U) : U ≤ T.subgroupB := hU.1

/-- A unipotent complement $U$, viewed inside $B$, is normal in $B$. -/
theorem normal_subgroupOf (hU : HasUnipotentComplement T U) :
    (U.subgroupOf T.subgroupB).Normal := hU.2.1

/-- Conjugation by any element of $B$ preserves a unipotent complement $U$. -/
theorem conj_mem (hU : HasUnipotentComplement T U) {b : G} (hb : b ∈ T.subgroupB) {u : G}
    (hu : u ∈ U) : b * u * b⁻¹ ∈ U :=
  hU.normal_subgroupOf.conj_mem ⟨u, hU.le_subgroupB hu⟩ hu ⟨b, hb⟩

/-- The join of the torus $T = B \cap N$ and a unipotent complement $U$ equals $B$. -/
theorem torus_sup_eq (hU : HasUnipotentComplement T U) : torusSubgroup T ⊔ U = T.subgroupB :=
  hU.2.2.1

/-- The torus $T = B \cap N$ and a unipotent complement $U$ intersect trivially. -/
theorem torus_inf_eq_bot (hU : HasUnipotentComplement T U) : torusSubgroup T ⊓ U = ⊥ := hU.2.2.2

private def torusToQuotientU (hU : HasUnipotentComplement T U) :
    let _ := hU.normal_subgroupOf
    torusSubgroup T →* T.subgroupB ⧸ U.subgroupOf T.subgroupB :=
  let _ := hU.normal_subgroupOf
  (QuotientGroup.mk' (U.subgroupOf T.subgroupB)).comp
    (Subgroup.inclusion (torusSubgroup_le_subgroupB T))

private theorem torusToQuotientU_bijective (hU : HasUnipotentComplement T U) :
    Function.Bijective (torusToQuotientU hU) := by
  let _ := hU.normal_subgroupOf
  refine ⟨?_, ?_⟩
  · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro t ht
    rw [MonoidHom.mem_ker, torusToQuotientU, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at ht
    have hmem : (t : G) ∈ torusSubgroup T ⊓ U := ⟨t.2, ht⟩
    rw [hU.torus_inf_eq_bot, Subgroup.mem_bot] at hmem
    exact Subtype.ext hmem
  · let L : Subgroup T.subgroupB :=
      (torusToQuotientU hU).range.comap (QuotientGroup.mk' (U.subgroupOf T.subgroupB))
    let M : Subgroup G := L.map T.subgroupB.subtype
    have hTM : torusSubgroup T ≤ M := fun g hg ↦ ⟨⟨g, hg.1⟩, ⟨⟨g, hg⟩, rfl⟩, rfl⟩
    have hUM : U ≤ M := fun u hu ↦ by
      let uB : T.subgroupB := ⟨u, hU.le_subgroupB hu⟩
      have hu1 : (QuotientGroup.mk uB : T.subgroupB ⧸ U.subgroupOf T.subgroupB) = 1 :=
        (QuotientGroup.eq_one_iff uB).mpr hu
      exact ⟨uB, show QuotientGroup.mk uB ∈ (torusToQuotientU hU).range from hu1.symm ▸ one_mem _,
        rfl⟩
    have hBM : T.subgroupB ≤ M := hU.torus_sup_eq ▸ sup_le hTM hUM
    intro q
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective (U.subgroupOf T.subgroupB) q
    obtain ⟨b', hb'L, hb'eq⟩ := hBM b.2
    exact (Subtype.ext hb'eq : b' = b) ▸ hb'L

/-- The canonical group isomorphism $B / U \simeq T$ induced by a Borel semidirect decomposition
$B = T \ltimes U$. -/
noncomputable def quotientUMulEquivTorus (hU : HasUnipotentComplement T U) :
    let _ := hU.normal_subgroupOf
    T.subgroupB ⧸ U.subgroupOf T.subgroupB ≃* torusSubgroup T :=
  let _ := hU.normal_subgroupOf
  (MulEquiv.ofBijective (torusToQuotientU hU) (torusToQuotientU_bijective hU)).symm

/-- The canonical torus projection homomorphism $B \to T$ with kernel $U$ associated to a Borel
unipotent complement $U$ of $T = B \cap N$ in $B$. -/
noncomputable def torusProj (hU : HasUnipotentComplement T U) :
    T.subgroupB →* torusSubgroup T :=
  let _ := hU.normal_subgroupOf
  hU.quotientUMulEquivTorus.toMonoidHom.comp (QuotientGroup.mk' (U.subgroupOf T.subgroupB))

/-- Definitional equality for `PaperLib.TitsSystem.HasUnipotentComplement.torusProj`. -/
lemma torusProj_def (hU : HasUnipotentComplement T U) :
    hU.torusProj =
      let _ := hU.normal_subgroupOf
      hU.quotientUMulEquivTorus.toMonoidHom.comp
        (QuotientGroup.mk' (U.subgroupOf T.subgroupB)) := (rfl)

/-- Forward evaluation of `HasUnipotentComplement.quotientUMulEquivTorus` on a coset. -/
@[simp]
theorem quotientUMulEquivTorus_mk (hU : HasUnipotentComplement T U) (b : T.subgroupB) :
    let _ := hU.normal_subgroupOf
    hU.quotientUMulEquivTorus (QuotientGroup.mk b) = hU.torusProj b := (rfl)

/-- Inverse evaluation of `HasUnipotentComplement.quotientUMulEquivTorus` on a torus element. -/
@[simp]
theorem quotientUMulEquivTorus_symm_apply (hU : HasUnipotentComplement T U) (t : torusSubgroup T) :
    let _ := hU.normal_subgroupOf
    hU.quotientUMulEquivTorus.symm t =
      QuotientGroup.mk ⟨t, (mem_torusSubgroup_iff.mp t.2).1⟩ := (rfl)

/-- The canonical torus projection `torusProj` restricts to the identity on the torus subgroup. -/
@[simp]
theorem torusProj_torus (hU : HasUnipotentComplement T U) (t : torusSubgroup T)
    (ht : (t : G) ∈ T.subgroupB := (mem_torusSubgroup_iff.mp t.2).1) :
    hU.torusProj ⟨t, ht⟩ = t := by
  let _ := hU.normal_subgroupOf
  exact hU.quotientUMulEquivTorus.apply_symm_apply t

/-- The canonical torus projection $B \to T$ is surjective. -/
theorem torusProj_surjective (hU : HasUnipotentComplement T U) :
    Function.Surjective hU.torusProj :=
  fun t ↦ ⟨⟨t, (mem_torusSubgroup_iff.mp t.2).1⟩, hU.torusProj_torus t⟩

/-- Characterization of the kernel of `torusProj`: `hU.torusProj b = 1 ↔ (b : G) ∈ U`. -/
@[simp]
theorem torusProj_eq_one_iff (hU : HasUnipotentComplement T U) {b : T.subgroupB} :
    hU.torusProj b = 1 ↔ (b : G) ∈ U := by
  let _ := hU.normal_subgroupOf
  rw [← hU.quotientUMulEquivTorus_mk, MulEquiv.map_eq_one_iff, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf]

/-- The kernel of the canonical torus projection $B \to T$ is $U$ viewed as a subgroup of $B$. -/
theorem ker_torusProj (hU : HasUnipotentComplement T U) :
    hU.torusProj.ker = U.subgroupOf T.subgroupB := by
  ext b; rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, hU.torusProj_eq_one_iff]

/-- Every element $b \in B$ factors uniquely as $b = t \cdot u$ with $t = \pi(b) \in T$ and
$u = \pi(b)^{-1} b \in U$. -/
theorem inv_torusProj_mul_mem (hU : HasUnipotentComplement T U) (b : T.subgroupB) :
    ((hU.torusProj b : G)⁻¹ * (b : G)) ∈ U := by
  let tB : T.subgroupB := ⟨hU.torusProj b, (mem_torusSubgroup_iff.mp (hU.torusProj b).2).1⟩
  refine (hU.torusProj_eq_one_iff (b := tB⁻¹ * b)).mp ?_
  rw [map_mul, map_inv, hU.torusProj_torus, inv_mul_cancel]

/-- Every element $b \in B$ also factors as $b = u' \cdot t$ with $t = \pi(b) \in T$ and
$u' = b \pi(b)^{-1} \in U$. -/
theorem mul_inv_torusProj_mem (hU : HasUnipotentComplement T U) (b : T.subgroupB) :
    ((b : G) * (hU.torusProj b : G)⁻¹) ∈ U := by
  let tB : T.subgroupB := ⟨hU.torusProj b, (mem_torusSubgroup_iff.mp (hU.torusProj b).2).1⟩
  refine (hU.torusProj_eq_one_iff (b := b * tB⁻¹)).mp ?_
  rw [map_mul, map_inv, hU.torusProj_torus, mul_inv_cancel]

/-- For a Borel unipotent complement $U$, the relative index $[B : U]$ equals $\lvert T \rvert$. -/
theorem relIndex_subgroupB (hU : HasUnipotentComplement T U) :
    U.relIndex T.subgroupB = Nat.card (torusSubgroup T) := by
  let _ := hU.normal_subgroupOf
  exact Nat.card_congr hU.quotientUMulEquivTorus.toEquiv

/-- The order of $B$ is the product $\lvert T \rvert \cdot \lvert U \rvert$ of the orders of its
torus and unipotent complement (holding unconditionally under `Nat.card`'s convention $0$ for
infinite cardinals). -/
theorem natCard_subgroupB (hU : HasUnipotentComplement T U) :
    Nat.card T.subgroupB = Nat.card (torusSubgroup T) * Nat.card U := by
  rw [← Subgroup.card_ker_mul_card_of_surjective hU.torusProj_surjective, hU.ker_torusProj,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hU.le_subgroupB).toEquiv, mul_comm]

/-- For any Borel unipotent complement $U$, the ambient normalizer $N_G(U)$ is precisely the Borel
subgroup $B$. -/
theorem normalizer_eq_subgroupB (hU : HasUnipotentComplement T U) :
    Subgroup.normalizer (U : Set G) = T.subgroupB := by
  have hBU : T.subgroupB ≤ Subgroup.normalizer (U : Set G) := fun b hb ↦
    Subgroup.mem_normalizer_iff.mpr fun u ↦ ⟨hU.conj_mem hb, fun hbu ↦
      (by group : b⁻¹ * (b * u * b⁻¹) * (b⁻¹)⁻¹ = u) ▸ hU.conj_mem (inv_mem hb) hbu⟩
  rw [← T.standardParabolic_eq_of_subgroupB_le hBU]
  have hempty :
      {s : T.simple | T.bruhatCell (s : T.WeylGroup) ⊆ Subgroup.normalizer (U : Set G)} = ∅ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hsN
    obtain ⟨r, hr_mk, hr_cell⟩ := T.exists_mem_bruhatCell (s : T.WeylGroup)
    have hrU : MulAut.conj (r : G) • U = U :=
      conj_smul_eq_self_iff_mem_normalizer.mpr (hsN hr_cell)
    have hrB : (r : G) ∈ Subgroup.normalizer (T.subgroupB : Set G) := by
      rw [← conj_smul_eq_self_iff_mem_normalizer, ← hU.torus_sup_eq,
        conj_smul_sup, conj_smul_torusSubgroup T r, hrU]
    rw [T.normalizer_subgroupB] at hrB
    exact T.simple_ne_one s.2
      (hr_mk ▸ (QuotientGroup.eq_one_iff r).mpr ((T.mem_intersection r).mpr hrB))
  rw [hempty, T.standardParabolic_empty]

end HasUnipotentComplement

end UnipotentComplement

section SplitBNPair

variable {G : Type*} [Group G]

/-- A Tits system $(B, N)$ in $G$ is **split of characteristic $p$** with unipotent subgroup
$U \le G$ if $U$ is a normal $p$-subgroup of $B$ complementing the torus $T = B \cap N$
($T \sqcup U = B$ and $T \cap U = 1$) such that $T$ has no nontrivial $p$-torsion. -/
def IsSplit (T : TitsSystem G) (p : ℕ) (U : Subgroup G) : Prop :=
  U ≤ T.subgroupB ∧ (U.subgroupOf T.subgroupB).Normal ∧ torusSubgroup T ⊔ U = T.subgroupB ∧
    torusSubgroup T ⊓ U = ⊥ ∧ IsPGroup p U ∧ ∀ t : torusSubgroup T, t ^ p = 1 → t = 1

/-- Definitional equality for `PaperLib.TitsSystem.IsSplit`. -/
lemma isSplit_def (T : TitsSystem G) (p : ℕ) (U : Subgroup G) :
    IsSplit T p U =
      (U ≤ T.subgroupB ∧ (U.subgroupOf T.subgroupB).Normal ∧ torusSubgroup T ⊔ U = T.subgroupB ∧
        torusSubgroup T ⊓ U = ⊥ ∧ IsPGroup p U ∧ ∀ t : torusSubgroup T, t ^ p = 1 → t = 1) := (rfl)

/-- Unfolding characterization of `PaperLib.TitsSystem.IsSplit` into its six defining clauses. -/
@[grind =]
theorem isSplit_iff {T : TitsSystem G} {p : ℕ} {U : Subgroup G} :
    IsSplit T p U ↔
      U ≤ T.subgroupB ∧ (U.subgroupOf T.subgroupB).Normal ∧ torusSubgroup T ⊔ U = T.subgroupB ∧
        torusSubgroup T ⊓ U = ⊥ ∧ IsPGroup p U ∧ ∀ t : torusSubgroup T, t ^ p = 1 → t = 1 :=
  Iff.rfl

/-- A Tits system $(B, N)$ is split at $p$ with unipotent subgroup $U$ if and only if $U$ is a
unipotent complement to $T = B \cap N$ in $B$, $U$ is a $p$-group, and $T$ has no nontrivial
$p$-torsion. -/
theorem isSplit_iff_hasUnipotentComplement {T : TitsSystem G} {p : ℕ} {U : Subgroup G} :
    IsSplit T p U ↔
      HasUnipotentComplement T U ∧ IsPGroup p U ∧ ∀ t : torusSubgroup T, t ^ p = 1 → t = 1 := by
  simp only [isSplit_iff, hasUnipotentComplement_iff, and_assoc]

/-- Over a finite torus $T = B \cap N$ and prime $p$, the $p$-torsion-freeness clause in
`PaperLib.TitsSystem.IsSplit` is equivalent to $\gcd(p, \lvert T \rvert) = 1$. -/
theorem isSplit_iff_coprime {T : TitsSystem G} {p : ℕ} {U : Subgroup G}
    [Finite (torusSubgroup T)] (hp : p.Prime) :
    IsSplit T p U ↔
      U ≤ T.subgroupB ∧ (U.subgroupOf T.subgroupB).Normal ∧ torusSubgroup T ⊔ U = T.subgroupB ∧
        torusSubgroup T ⊓ U = ⊥ ∧ IsPGroup p U ∧ p.Coprime (Nat.card (torusSubgroup T)) := by
  rw [isSplit_iff, forall_pow_eq_one_iff_coprime_card hp]

namespace IsSplit

variable {T : TitsSystem G} {p : ℕ} {U : Subgroup G}

/-- The unipotent subgroup $U$ of a split $(B, N)$-pair is a Borel unipotent complement to
$T = B \cap N$. -/
theorem hasUnipotentComplement (hS : IsSplit T p U) : HasUnipotentComplement T U :=
  ⟨hS.1, hS.2.1, hS.2.2.1, hS.2.2.2.1⟩

/-- The unipotent subgroup $U$ of a split $(B, N)$-pair is contained in $B$. -/
theorem le_subgroupB (hS : IsSplit T p U) : U ≤ T.subgroupB :=
  hS.hasUnipotentComplement.le_subgroupB

/-- The unipotent subgroup $U$, viewed inside $B$, is normal in $B$. -/
theorem normal_subgroupOf (hS : IsSplit T p U) : (U.subgroupOf T.subgroupB).Normal :=
  hS.hasUnipotentComplement.normal_subgroupOf

/-- Conjugation by any element of $B$ preserves $U$. -/
theorem conj_mem (hS : IsSplit T p U) {b : G} (hb : b ∈ T.subgroupB) {u : G} (hu : u ∈ U) :
    b * u * b⁻¹ ∈ U := hS.hasUnipotentComplement.conj_mem hb hu

/-- The join of the torus $T = B \cap N$ and $U$ equals $B$. -/
theorem torus_sup_eq (hS : IsSplit T p U) : torusSubgroup T ⊔ U = T.subgroupB :=
  hS.hasUnipotentComplement.torus_sup_eq

/-- The torus $T = B \cap N$ and $U$ intersect trivially. -/
theorem torus_inf_eq_bot (hS : IsSplit T p U) : torusSubgroup T ⊓ U = ⊥ :=
  hS.hasUnipotentComplement.torus_inf_eq_bot

/-- The unipotent subgroup $U$ of a split $(B, N)$-pair of characteristic $p$ is a $p$-group. -/
theorem isPGroup (hS : IsSplit T p U) : IsPGroup p U := hS.2.2.2.2.1

/-- The torus $T = B \cap N$ has no nontrivial elements of exponent $p$. -/
theorem eq_one_of_pow_eq_one (hS : IsSplit T p U) {t : torusSubgroup T} (ht : t ^ p = 1) :
    t = 1 := hS.2.2.2.2.2 t ht

/-- Every element of the torus $T = B \cap N$ killed by a prime power $p^k$ is trivial. -/
theorem eq_one_of_pow_pow_eq_one (hS : IsSplit T p U) {t : torusSubgroup T} {k : ℕ}
    (ht : t ^ p ^ k = 1) : t = 1 :=
  PaperLib.eq_one_of_pow_pow_eq_one hS.2.2.2.2.2 t k ht

/-- When $T = B \cap N$ is finite and $p$ is prime, $p$ is coprime to $\lvert T \rvert$. -/
theorem coprime_natCard_torusSubgroup [Finite (torusSubgroup T)] (hS : IsSplit T p U)
    (hp : p.Prime) : p.Coprime (Nat.card (torusSubgroup T)) :=
  (forall_pow_eq_one_iff_coprime_card hp).mp hS.2.2.2.2.2

/-- In any split $(B, N)$-pair, the ambient normalizer $N_G(U)$ of the unipotent subgroup $U$ is
precisely the Borel subgroup $B$. -/
theorem normalizer_eq_subgroupB (hS : IsSplit T p U) :
    Subgroup.normalizer (U : Set G) = T.subgroupB :=
  hS.hasUnipotentComplement.normalizer_eq_subgroupB

/-- **Unipotent-Borel conjugate intersection identity**: for any $n \in N$, an element of $U$ lying
in $n B n^{-1}$ already lies in $n U n^{-1}$, because its torus projection in $B$ has $p$-power
order and $T$ has no nontrivial $p$-torsion. -/
theorem u_inf_conj_subgroupB_eq (hS : IsSplit T p U) (n : T.subgroupN) :
    U ⊓ (MulAut.conj (n : G) • T.subgroupB) = U ⊓ (MulAut.conj (n : G) • U) := by
  refine le_antisymm ?_
    (inf_le_inf_left U (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hS.le_subgroupB))
  intro x hx
  rcases Subgroup.mem_inf.mp hx with ⟨hxU, hxB⟩
  refine Subgroup.mem_inf.mpr ⟨hxU, ?_⟩
  rw [mem_conj_smul_iff] at hxB ⊢
  let b : T.subgroupB := ⟨(n : G)⁻¹ * x * (n : G), hxB⟩
  obtain ⟨k, hk⟩ := hS.isPGroup ⟨x, hxU⟩
  have hxpow : x ^ p ^ k = 1 := by
    simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val hk
  have hbpow : b ^ p ^ k = 1 := Subtype.ext <| by
    rw [Subgroup.coe_pow, OneMemClass.coe_one]
    change ((n : G)⁻¹ * x * (n : G)) ^ p ^ k = 1
    have hconj : ((n : G)⁻¹ * x * (n : G)) ^ p ^ k = (n : G)⁻¹ * x ^ p ^ k * (n : G) := by
      simpa only [MulAut.conj_apply, inv_inv] using
        (map_pow (MulAut.conj (n : G)⁻¹) x (p ^ k)).symm
    rw [hconj, hxpow, mul_one, inv_mul_cancel]
  exact hS.hasUnipotentComplement.torusProj_eq_one_iff.mp <|
    hS.eq_one_of_pow_pow_eq_one (k := k) (by rw [← map_pow, hbpow, map_one])

/-- **Borel conjugate intersection decomposition**: for any $n \in N$,
$B \cap n B n^{-1} = T \sqcup (U \cap n U n^{-1})$. -/
theorem subgroupB_inf_conj_subgroupB_eq (hS : IsSplit T p U) (n : T.subgroupN) :
    T.subgroupB ⊓ (MulAut.conj (n : G) • T.subgroupB) =
      torusSubgroup T ⊔ (U ⊓ (MulAut.conj (n : G) • U)) := by
  have hTle : torusSubgroup T ≤ T.subgroupB ⊓ (MulAut.conj (n : G) • T.subgroupB) :=
    le_inf (torusSubgroup_le_subgroupB T) <| (conj_smul_torusSubgroup T n).symm ▸
      Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr (torusSubgroup_le_subgroupB T)
  have hUle : U ⊓ (MulAut.conj (n : G) • U) ≤
      T.subgroupB ⊓ (MulAut.conj (n : G) • T.subgroupB) :=
    inf_le_inf hS.le_subgroupB
      (Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr hS.le_subgroupB)
  refine le_antisymm ?_ (sup_le hTle hUle)
  intro g hg
  rcases Subgroup.mem_inf.mp hg with ⟨hgB, hgConjB⟩
  let b : T.subgroupB := ⟨g, hgB⟩
  let t : torusSubgroup T := hS.hasUnipotentComplement.torusProj b
  have hu : (t : G)⁻¹ * g ∈ U ⊓ (MulAut.conj (n : G) • U) := by
    rw [← hS.u_inf_conj_subgroupB_eq n]
    exact ⟨hS.hasUnipotentComplement.inv_torusProj_mul_mem b,
      mul_mem ((MulAut.conj (n : G) • T.subgroupB).inv_mem (Subgroup.mem_inf.mp (hTle t.2)).2)
        hgConjB⟩
  rw [(mul_inv_cancel_left (t : G) g).symm]
  exact mul_mem (Subgroup.mem_sup_left t.2) (Subgroup.mem_sup_right hu)

/-- The torus $T = B \cap N$ meets $U \cap n U n^{-1}$ trivially for every $n \in N$. -/
theorem torusSubgroup_inf_u_inf_conj_eq_bot (hS : IsSplit T p U) (n : T.subgroupN) :
    torusSubgroup T ⊓ (U ⊓ (MulAut.conj (n : G) • U)) = ⊥ :=
  le_bot_iff.mp <| (inf_le_inf_left (torusSubgroup T) inf_le_left).trans hS.torus_inf_eq_bot.le

/-- **Relative-index identity for Borel conjugates**: for any $n \in N$,
$[U : U \cap n U n^{-1}] = [B : B \cap n B n^{-1}]$, proved without finiteness hypotheses via an
explicit left-coset bijection $U / (U \cap n U n^{-1}) \simeq B / (B \cap n B n^{-1})$. -/
theorem relIndex_u_inf_conj_eq (hS : IsSplit T p U) (n : T.subgroupN) :
    (U ⊓ (MulAut.conj (n : G) • U)).relIndex U =
      (T.subgroupB ⊓ (MulAut.conj (n : G) • T.subgroupB)).relIndex T.subgroupB := by
  let Un : Subgroup G := U ⊓ (MulAut.conj (n : G) • U)
  let Bn : Subgroup G := T.subgroupB ⊓ (MulAut.conj (n : G) • T.subgroupB)
  have hUBn : U ⊓ Bn = Un := by
    rw [← inf_assoc, inf_of_le_left hS.le_subgroupB, hS.u_inf_conj_subgroupB_eq n]
  let f : U ⧸ Un.subgroupOf U → T.subgroupB ⧸ Bn.subgroupOf T.subgroupB :=
    fun q ↦ Quotient.liftOn' q
      (fun u : U ↦ QuotientGroup.mk (⟨(u : G), hS.le_subgroupB u.2⟩ : T.subgroupB))
      fun u₁ u₂ hrel ↦ QuotientGroup.eq.mpr <| Subgroup.mem_subgroupOf.mpr <| by
        have hm : ((u₁⁻¹ * u₂ : U) : G) ∈ Un :=
          Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hrel)
        exact (hUBn.symm ▸ hm).2
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro q₁ q₂ hfq
    induction q₁ using QuotientGroup.induction_on with
    | H u₁ =>
      induction q₂ using QuotientGroup.induction_on with
      | H u₂ =>
        refine QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr ?_)
        have hUn : ((u₁ : G)⁻¹ * (u₂ : G)) ∈ U ⊓ Bn :=
          ⟨U.mul_mem (U.inv_mem u₁.2) u₂.2, Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp hfq)⟩
        rwa [hUBn] at hUn
  · intro qb
    induction qb using QuotientGroup.induction_on with
    | H b =>
      let t : torusSubgroup T := hS.hasUnipotentComplement.torusProj b
      let u : U := ⟨(b : G) * (t : G)⁻¹, hS.hasUnipotentComplement.mul_inv_torusProj_mem b⟩
      refine ⟨QuotientGroup.mk u, QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mpr ?_)⟩
      have heq : (⟨(u : G), hS.le_subgroupB u.2⟩⁻¹ * b : T.subgroupB).val = (t : G) := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, u]; group
      rw [heq]
      have htConj : (t : G) ∈ MulAut.conj (n : G) • torusSubgroup T :=
        (conj_smul_torusSubgroup T n).symm ▸ t.2
      exact ⟨torusSubgroup_le_subgroupB T t.2,
        Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr (torusSubgroup_le_subgroupB T) htConj⟩

end IsSplit

end SplitBNPair

section SteinbergAndSylow

variable {G : Type*} [Group G]

private theorem conj_subgroupB_eq_of_leftRel (T : TitsSystem G) {n m : T.subgroupN}
    (h : QuotientGroup.leftRel T.intersection n m) :
    MulAut.conj (m : G) • T.subgroupB = MulAut.conj (n : G) • T.subgroupB := by
  have hmn : (n : G)⁻¹ * (m : G) ∈ T.subgroupB :=
    (T.mem_intersection (n⁻¹ * m)).mp (QuotientGroup.leftRel_apply.mp h)
  have hconjB : MulAut.conj ((n : G)⁻¹ * (m : G)) • T.subgroupB = T.subgroupB := by
    rw [conj_smul_eq_self_iff_mem_normalizer, T.normalizer_subgroupB]
    exact hmn
  conv_lhs => rw [(mul_inv_cancel_left (n : G) (m : G)).symm, map_mul, mul_smul, hconjB]

/-- The index $[B : B \cap \dot{w} B \dot{w}^{-1}]$ attached to a Weyl-group element
$w \in W = N / (B \cap N)$, independent of the representative $\dot{w} \in N$. -/
noncomputable def bruhatCellIndex (T : TitsSystem G) (w : T.WeylGroup) : ℕ :=
  Quotient.liftOn' w
    (fun n : T.subgroupN ↦
      (T.subgroupB ⊓ (MulAut.conj (n : G) • T.subgroupB)).relIndex T.subgroupB)
    fun _ _ h ↦ by rw [conj_subgroupB_eq_of_leftRel T h]

/-- On the Weyl class of $n \in N$, `bruhatCellIndex` evaluates to the relative index
$[B : B \cap n B n^{-1}]$. -/
@[simp]
theorem bruhatCellIndex_mk (T : TitsSystem G) (n : T.subgroupN) :
    bruhatCellIndex T (QuotientGroup.mk n) =
      (T.subgroupB ⊓ (MulAut.conj (n : G) • T.subgroupB)).relIndex T.subgroupB := (rfl)

/-- The Bruhat cell index at the identity Weyl element `1` equals `1`. -/
@[simp]
theorem bruhatCellIndex_one (T : TitsSystem G) : bruhatCellIndex T 1 = 1 := by
  rw [← QuotientGroup.mk_one, bruhatCellIndex_mk, Subgroup.coe_one, map_one, one_smul,
    inf_idem, Subgroup.relIndex_self]

/-- In a split $(B, N)$-pair, the Bruhat cell index at the class of $n \in N$ equals the
unipotent relative index $[U : U \cap n U n^{-1}]$. -/
theorem IsSplit.bruhatCellIndex_mk {T : TitsSystem G} {p : ℕ} {U : Subgroup G}
    (hS : IsSplit T p U) (n : T.subgroupN) :
    bruhatCellIndex T (QuotientGroup.mk n) =
      (U ⊓ (MulAut.conj (n : G) • U)).relIndex U :=
  (hS.relIndex_u_inf_conj_eq n).symm

private noncomputable def cosetWeylIndex (T : TitsSystem G) (x : G ⧸ T.subgroupB) : T.WeylGroup :=
  (bruhatDoubleCosetEquiv T).symm <|
    Quotient.liftOn' x (DoubleCoset.mk T.subgroupB T.subgroupB) fun a b hab ↦
      DoubleCoset.eq.mpr ⟨1, one_mem _, a⁻¹ * b, QuotientGroup.leftRel_apply.mp hab, by simp⟩

private theorem card_fiber_cosetWeylIndex (T : TitsSystem G) (w : T.WeylGroup) :
    Nat.card {x : G ⧸ T.subgroupB // cosetWeylIndex T x = w} = bruhatCellIndex T w := by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  have hfib : ∀ x : G ⧸ T.subgroupB,
      cosetWeylIndex T x = QuotientGroup.mk n ↔
        x ∈ MulAction.orbit T.subgroupB ((n : G) : G ⧸ T.subgroupB) := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H g =>
      change (bruhatDoubleCosetEquiv T).symm (DoubleCoset.mk T.subgroupB T.subgroupB g) =
        QuotientGroup.mk n ↔ _
      rw [Equiv.symm_apply_eq, bruhatDoubleCosetEquiv_mk, doubleCosetMk_eq_mk_iff_mem,
        mem_doubleCoset_iff_mk_mem_orbit]
  have hstab : MulAction.stabilizer T.subgroupB ((n : G) : G ⧸ T.subgroupB) =
      (T.subgroupB ⊓ (MulAut.conj (n : G) • T.subgroupB)).subgroupOf T.subgroupB := by
    ext b
    rw [MulAction.mem_stabilizer_iff, Subgroup.smul_def, MulAction.Quotient.smul_coe, smul_eq_mul,
      QuotientGroup.eq, Subgroup.mem_subgroupOf, Subgroup.mem_inf, mem_conj_smul_iff]
    have hinv_eq : (((b : G) * (n : G))⁻¹ * (n : G))⁻¹ = (n : G)⁻¹ * (b : G) * (n : G) := by group
    rw [← inv_mem_iff (x := ((b : G) * (n : G))⁻¹ * (n : G)), hinv_eq]
    exact ⟨fun hb ↦ ⟨b.2, hb⟩, fun hb ↦ hb.2⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight hfib),
    Nat.card_congr (MulAction.orbitEquivQuotientStabilizer T.subgroupB
      ((n : G) : G ⧸ T.subgroupB)),
    hstab, bruhatCellIndex_mk]
  rfl

/-- **Bruhat index sum formula** (`Finset` form): in a finite group $G$ with a Tits system
$(B, N)$, the index $[G : B]$ is the sum over $w \in W$ of the Bruhat cell indices
$[B : B \cap \dot{w} B \dot{w}^{-1}]$. -/
theorem sum_bruhatCellIndex [Finite G] (T : TitsSystem G) [Fintype T.WeylGroup] :
    ∑ w : T.WeylGroup, bruhatCellIndex T w = T.subgroupB.index := by
  rw [Subgroup.index, ← Nat.card_congr (Equiv.sigmaFiberEquiv (cosetWeylIndex T)), Nat.card_sigma]
  exact Fintype.sum_congr _ _ fun w ↦ (card_fiber_cosetWeylIndex T w).symm

/-- **Bruhat index sum formula** (`finsum` form, requiring no `Fintype` instance on $W$): in a
finite group $G$ with a Tits system $(B, N)$, $\sum_{w \in W} [B : B \cap \dot{w} B \dot{w}^{-1}]
= [G : B]$. -/
theorem finsum_bruhatCellIndex [Finite G] (T : TitsSystem G) :
    ∑ᶠ w : T.WeylGroup, bruhatCellIndex T w = T.subgroupB.index := by
  classical
  have : Fintype T.WeylGroup := Fintype.ofFinite T.WeylGroup
  rw [finsum_eq_sum_of_fintype, sum_bruhatCellIndex]

/-- Any $n \in N$ representing a non-identity element of the Weyl group $W = N / (B \cap N)$ lies
outside $B$. -/
theorem coe_notMem_subgroupB_of_mk_ne_one {T : TitsSystem G} {n : T.subgroupN}
    (hn : (QuotientGroup.mk n : T.WeylGroup) ≠ 1) : (n : G) ∉ T.subgroupB :=
  fun hnB ↦ hn ((QuotientGroup.eq_one_iff n).mpr ((T.mem_intersection n).mpr hnB))

/-- When $N_G(U) = B$, conjugating $U$ by any representative $n \in N$ of a non-identity Weyl
element yields a subgroup distinct from $U$. -/
theorem conj_smul_ne_self_of_mk_ne_one {T : TitsSystem G} {U : Subgroup G}
    (hN : Subgroup.normalizer (U : Set G) = T.subgroupB) {n : T.subgroupN}
    (hn : (QuotientGroup.mk n : T.WeylGroup) ≠ 1) : MulAut.conj (n : G) • U ≠ U := by
  rw [ne_eq, conj_smul_eq_self_iff_mem_normalizer, hN]; exact coe_notMem_subgroupB_of_mk_ne_one hn

/-- In a finite group $G$ with $N_G(U) = B$, for every $n \in N$ with non-identity Weyl class,
$U \cap n U n^{-1}$ is a strict subgroup of $U$. -/
theorem inf_conj_smul_lt_of_mk_ne_one [Finite G] {T : TitsSystem G} {U : Subgroup G}
    (hN : Subgroup.normalizer (U : Set G) = T.subgroupB) {n : T.subgroupN}
    (hn : (QuotientGroup.mk n : T.WeylGroup) ≠ 1) : U ⊓ (MulAut.conj (n : G) • U) < U := by
  refine lt_of_le_of_ne inf_le_left fun heq ↦ conj_smul_ne_self_of_mk_ne_one hN hn ?_
  have hle : U ≤ MulAut.conj (n : G) • U := inf_eq_left.mp heq
  have hcard : Nat.card (U.subgroupOf (MulAut.conj (n : G) • U)) =
      Nat.card (MulAut.conj (n : G) • U : Subgroup G) := by
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv]
    exact Nat.card_congr (Subgroup.equivSMul (MulAut.conj (n : G)) U).toEquiv
  have hmul := (U.subgroupOf (MulAut.conj (n : G) • U)).card_mul_index
  rw [hcard] at hmul
  have hidx : U.relIndex (MulAut.conj (n : G) • U) = 1 :=
    Nat.eq_of_mul_eq_mul_left Nat.card_pos (hmul.trans (mul_one _).symm)
  exact le_antisymm (Subgroup.relIndex_eq_one.mp hidx) hle

/-- In a finite group $G$ where $U$ is a $p$-group with $N_G(U) = B$, the relative index
$[U : U \cap n U n^{-1}]$ is divisible by $p$ for every $n \in N$ with non-identity Weyl class. -/
theorem dvd_relIndex_inf_conj_smul_of_mk_ne_one [Finite G] {T : TitsSystem G} {p : ℕ}
    [Fact p.Prime] {U : Subgroup G} (hP : IsPGroup p U)
    (hN : Subgroup.normalizer (U : Set G) = T.subgroupB) {n : T.subgroupN}
    (hn : (QuotientGroup.mk n : T.WeylGroup) ≠ 1) :
    p ∣ (U ⊓ (MulAut.conj (n : G) • U)).relIndex U := by
  obtain ⟨k, hk⟩ := hP.index ((U ⊓ (MulAut.conj (n : G) • U)).subgroupOf U)
  change p ∣ ((U ⊓ (MulAut.conj (n : G) • U)).subgroupOf U).index
  rw [hk]
  refine dvd_pow_self p fun hk0 ↦ ?_
  rw [hk0, pow_zero] at hk
  exact (inf_conj_smul_lt_of_mk_ne_one hN hn).not_ge (Subgroup.relIndex_eq_one.mp hk)

namespace IsSplit

variable {T : TitsSystem G} {p : ℕ} {U : Subgroup G}

/-- In a finite group with a split $(B, N)$-pair of prime characteristic $p$ and $N_G(U) = B$,
every non-identity Weyl cell index $[B : B \cap \dot{w} B \dot{w}^{-1}]$ is divisible by $p$. -/
theorem dvd_bruhatCellIndex_of_ne_one [Fact p.Prime] [Finite G] (hS : IsSplit T p U)
    (hN : Subgroup.normalizer (U : Set G) = T.subgroupB) {w : T.WeylGroup} (hw : w ≠ 1) :
    p ∣ bruhatCellIndex T w := by
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w; rw [hS.bruhatCellIndex_mk]
  exact dvd_relIndex_inf_conj_smul_of_mk_ne_one hS.isPGroup hN hw

/-- **Steinberg congruence**: in a finite group $G$ with a split $(B, N)$-pair of prime
characteristic $p$ and $N_G(U) = B$, the Borel index satisfies $[G : B] \equiv 1 \pmod{p}$. -/
theorem index_subgroupB_modEq_one [Fact p.Prime] [Finite G] (hS : IsSplit T p U)
    (hN : Subgroup.normalizer (U : Set G) = T.subgroupB) :
    T.subgroupB.index ≡ 1 [MOD p] := by
  classical
  have : Fintype T.WeylGroup := Fintype.ofFinite T.WeylGroup
  rw [← sum_bruhatCellIndex T, ← Finset.add_sum_erase Finset.univ (bruhatCellIndex T)
    (Finset.mem_univ (1 : T.WeylGroup)), bruhatCellIndex_one]
  have hdvd : p ∣ ∑ w ∈ Finset.univ.erase 1, bruhatCellIndex T w :=
    Finset.dvd_sum fun w hw ↦ hS.dvd_bruhatCellIndex_of_ne_one hN (Finset.ne_of_mem_erase hw)
  simpa only [add_zero] using (Nat.ModEq.refl 1).add (Nat.modEq_zero_iff_dvd.mpr hdvd)

/-- In a finite group $G$ with a split $(B, N)$-pair of prime characteristic $p$ and $N_G(U) = B$,
$p$ is coprime to $[G : B]$. -/
theorem coprime_index_subgroupB [Fact p.Prime] [Finite G] (hS : IsSplit T p U)
    (hN : Subgroup.normalizer (U : Set G) = T.subgroupB) :
    p.Coprime T.subgroupB.index := by
  have hp : p.Prime := Fact.out
  rw [hp.coprime_iff_not_dvd]
  intro hdvd
  have hmod := (Nat.modEq_zero_iff_dvd.mpr hdvd).symm.trans (hS.index_subgroupB_modEq_one hN)
  exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp hmod.symm)

/-- In a finite group $G$ with a split $(B, N)$-pair of prime characteristic $p$ and $N_G(U) = B$,
$p$ is coprime to $[G : U]$. -/
theorem coprime_index [Fact p.Prime] [Finite G] (hS : IsSplit T p U)
    (hN : Subgroup.normalizer (U : Set G) = T.subgroupB) :
    p.Coprime U.index := by
  rw [← Subgroup.relIndex_mul_index hS.le_subgroupB, hS.hasUnipotentComplement.relIndex_subgroupB]
  exact (hS.coprime_natCard_torusSubgroup Fact.out).mul_right (hS.coprime_index_subgroupB hN)

/-- **Sylow $p$-subgroup of a split $(B, N)$-pair**: in a finite group $G$ with a split
$(B, N)$-pair of prime characteristic $p$ satisfying $N_G(U) = B$, the unipotent subgroup $U$
is a Sylow $p$-subgroup of $G$. -/
def sylow [Fact p.Prime] [Finite G] (hS : IsSplit T p U)
    (hN : Subgroup.normalizer (U : Set G) = T.subgroupB) : Sylow p G :=
  hS.isPGroup.toSylow ((Fact.out : p.Prime).coprime_iff_not_dvd.mp (hS.coprime_index hN))

/-- Definitional equality for `PaperLib.TitsSystem.IsSplit.sylow`. -/
lemma sylow_def [Fact p.Prime] [Finite G] (hS : IsSplit T p U)
    (hN : Subgroup.normalizer (U : Set G) = T.subgroupB) :
    hS.sylow hN =
      hS.isPGroup.toSylow ((Fact.out : p.Prime).coprime_iff_not_dvd.mp (hS.coprime_index hN)) :=
  (rfl)

/-- Coercing `IsSplit.sylow` to a subgroup of $G$ recovers the unipotent subgroup $U$. -/
@[simp]
theorem coe_sylow [Fact p.Prime] [Finite G] (hS : IsSplit T p U)
    (hN : Subgroup.normalizer (U : Set G) = T.subgroupB) : (hS.sylow hN : Subgroup G) = U := (rfl)

/-- Membership in `IsSplit.sylow` coincides with membership in the unipotent subgroup $U$. -/
@[simp]
theorem mem_sylow [Fact p.Prime] [Finite G] (hS : IsSplit T p U)
    (hN : Subgroup.normalizer (U : Set G) = T.subgroupB) {g : G} : g ∈ hS.sylow hN ↔ g ∈ U :=
  Iff.rfl

end IsSplit

end SteinbergAndSylow

end TitsSystem

namespace ZMod

/-- For every modulus $n + 3 \ge 3$, the unit group $(\mathbb{Z}/(n + 3)\mathbb{Z})^\times$ is
nontrivial, witnessed by $1 \ne -1$. -/
instance instNontrivialUnitsSuccThree (n : ℕ) : Nontrivial (_root_.ZMod (n + 3))ˣ where
  exists_pair_ne := by
    refine ⟨1, -1, fun h ↦ ?_⟩
    have hval : (1 : _root_.ZMod (n + 3)).val = (-1 : _root_.ZMod (n + 3)).val :=
      congrArg (fun u : (_root_.ZMod (n + 3))ˣ ↦ (u : _root_.ZMod (n + 3)).val) h
    have h1 : (1 : _root_.ZMod (n + 3)).val = 1 := _root_.ZMod.val_one'' (by omega)
    have hneg1 : (-1 : _root_.ZMod (n + 3)).val = n + 2 := _root_.ZMod.val_neg_one (n + 2)
    omega

end ZMod

open Matrix

section GeneralLinearSplit

/-- The torus subgroup $B \cap N$ of the standard Tits system of $\mathrm{GL}_{n+1}(k)$ is the
diagonal torus. -/
@[simp]
theorem glTitsSystem_torusSubgroup (k : Type*) [Field k] [Nontrivial kˣ] (n : ℕ) :
    TitsSystem.torusSubgroup (glTitsSystem k n) = diagonalTorus k (n + 1) := by
  rw [TitsSystem.torusSubgroup_def, glTitsSystem_subgroupB, glTitsSystem_subgroupN]
  exact UpperTriangularGroup.inf_normalizer_diagonalTorus_eq

/-- **Standard Borel unipotent complement of $\mathrm{GL}_{n+1}(k)$**: over **every** field $k$
with $\lvert k^\times \rvert \ge 2$ (including characteristic $0$), the upper-unitriangular
subgroup `TauCeti.upperUnitriangularGroup` is a unipotent complement to the diagonal torus in the
Borel subgroup of `TauCeti.glTitsSystem`. -/
theorem hasUnipotentComplement_glTitsSystem (k : Type*) [Field k] [Nontrivial kˣ] (n : ℕ) :
    TitsSystem.HasUnipotentComplement (glTitsSystem k n)
      (upperUnitriangularGroup (Fin (n + 1)) k) := by
  rw [TitsSystem.hasUnipotentComplement_iff, glTitsSystem_torusSubgroup]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [glTitsSystem_subgroupB]
    exact UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup
  · refine ⟨fun u hu b ↦ ?_⟩
    rw [Subgroup.mem_subgroupOf] at hu ⊢
    let b' : upperTriangularGroup (Fin (n + 1)) k :=
      ⟨b.1, by simpa only [glTitsSystem_subgroupB] using b.2⟩
    let u' : upperTriangularGroup (Fin (n + 1)) k :=
      ⟨u.1, UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup hu⟩
    have hu1 : UpperTriangularGroup.diag u' = 1 := UpperTriangularGroup.diag_eq_one_iff.mpr hu
    have hdiag : UpperTriangularGroup.diag (b' * u' * b'⁻¹) = 1 := by
      rw [map_mul, map_mul, hu1, mul_one, map_inv, mul_inv_cancel]
    exact UpperTriangularGroup.diag_eq_one_iff.mp hdiag
  · rw [glTitsSystem_subgroupB]
    refine le_antisymm (sup_le UpperTriangularGroup.diagonalTorus_le
      UpperTriangularGroup.upperUnitriangularGroup_le_upperTriangularGroup) fun g hg ↦ ?_
    let d := UpperTriangularGroup.diag ⟨g, hg⟩
    have hu : g * (diagGL d)⁻¹ ∈ upperUnitriangularGroup (Fin (n + 1)) k :=
      (UpperTriangularGroup.mul_inv_diagGL_mem_upperUnitriangularGroup_iff ⟨g, hg⟩ d).mpr rfl
    have hd : diagGL d ∈ diagonalTorus k (n + 1) :=
      mem_diagonalTorus_iff_exists_diagGL.mpr ⟨d, rfl⟩
    rw [(by group : g = (g * (diagGL d)⁻¹) * diagGL d)]
    exact mul_mem (Subgroup.mem_sup_right hu) (Subgroup.mem_sup_left hd)
  · rw [eq_bot_iff]
    rintro g ⟨hgT, hgU⟩
    obtain ⟨d, rfl⟩ := mem_diagonalTorus_iff_exists_diagGL.mp hgT
    have hd1 : d = 1 := funext fun i ↦ Units.ext <| by
      simpa only [diagGL_apply, ↓reduceIte, Pi.one_apply, Units.val_one] using
        UpperUnitriangularGroup.apply_diag ⟨diagGL d, hgU⟩ i
    rw [hd1, map_one, Subgroup.mem_bot]

/-- **Standard split $(B, N)$-pair of $\mathrm{GL}_{n+1}(k)$**: over any field $k$ of prime
characteristic $p$ with $\lvert k^\times \rvert \ge 2$, the standard Tits system
`TauCeti.glTitsSystem` is split of characteristic $p$ with unipotent subgroup
`TauCeti.upperUnitriangularGroup`. -/
theorem isSplit_glTitsSystem (k : Type*) [Field k] [Nontrivial kˣ] (p : ℕ) [Fact p.Prime]
    [CharP k p] (n : ℕ) :
    TitsSystem.IsSplit (glTitsSystem k n) p (upperUnitriangularGroup (Fin (n + 1)) k) := by
  rw [TitsSystem.isSplit_iff_hasUnipotentComplement]
  refine ⟨hasUnipotentComplement_glTitsSystem k n, isPGroup_upperUnitriangularGroup, fun t ht ↦ ?_⟩
  have htT : (t : GL (Fin (n + 1)) k) ∈ diagonalTorus k (n + 1) := by
    simpa only [glTitsSystem_torusSubgroup] using t.2
  obtain ⟨d, hd⟩ := mem_diagonalTorus_iff_exists_diagGL.mp htT
  have hdpow : diagGL (d ^ p) = diagGL 1 := by
    rw [map_pow, hd, map_one]
    simpa only [Subgroup.coe_pow, OneMemClass.coe_one] using congrArg Subtype.val ht
  have hd_pow_eq : d ^ p = 1 := diagGL_injective hdpow
  have hd1 : d = 1 := funext fun i ↦ Units.ext <| by
    have hip : (d i : k) ^ p = 1 := by
      simpa only [Pi.pow_apply, Pi.one_apply, Units.val_pow_eq_pow_val, Units.val_one] using
        congrArg Units.val (congrFun hd_pow_eq i)
    have hsub : ((d i : k) - 1) ^ p = 0 := by rw [sub_pow_char, hip, one_pow, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
  exact Subtype.ext (by rw [← hd, hd1, map_one, OneMemClass.coe_one])

/-- Over any semiring $k$ with $\lvert k^\times \rvert \ge 2$, $\mathrm{GL}_{n+1}(k)$ is
nontrivial. -/
theorem nontrivial_gl_fin_succ (k : Type*) [Semiring k] [Nontrivial kˣ] (n : ℕ) :
    Nontrivial (GL (Fin (n + 1)) k) :=
  (diagGL_injective (k := k) (ι := Fin (n + 1))).nontrivial

/-- On $\mathrm{GL}_2(\mathbb{Z}/3\mathbb{Z})$, the trivial subgroup $\bot$ is not a Borel
unipotent complement because the diagonal torus does not exhaust the upper-triangular Borel
subgroup. -/
theorem not_hasUnipotentComplement_glTitsSystem_zmod3_bot :
    ¬ TitsSystem.HasUnipotentComplement (glTitsSystem (ZMod 3) 1) ⊥ := by
  intro hU
  have hB : diagonalTorus (ZMod 3) 2 = upperTriangularGroup (Fin 2) (ZMod 3) := by
    have hsup := hU.torus_sup_eq
    rwa [glTitsSystem_torusSubgroup, sup_bot_eq, glTitsSystem_subgroupB] at hsup
  let u : GL (Fin 2) (ZMod 3) :=
    transvectionUnit (show (0 : Fin 2) ≠ 1 by decide) (1 : ZMod 3)
  have huB : u ∈ upperTriangularGroup (Fin 2) (ZMod 3) :=
    transvectionUnit_mem_upperTriangularGroup (show (0 : Fin 2) < 1 by decide) (1 : ZMod 3)
  rw [← hB, mem_diagonalTorus_iff] at huB
  have h01 : (u : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 1 = 0 :=
    huB (show (0 : Fin 2) ≠ 1 by decide)
  rw [show (u : Matrix (Fin 2) (Fin 2) (ZMod 3)) =
      Matrix.transvection (0 : Fin 2) 1 (1 : ZMod 3) from coe_transvectionUnit _ _,
    Matrix.transvection] at h01
  simp at h01

/-- Domain-authentic nontrivial existential positive witness for
`PaperLib.TitsSystem.HasUnipotentComplement`. -/
theorem exists_nontrivial_hasUnipotentComplement :
    ∃ (T : TitsSystem (GL (Fin 2) (ZMod 3))) (U : Subgroup (GL (Fin 2) (ZMod 3))),
      Nontrivial (GL (Fin 2) (ZMod 3)) ∧ TitsSystem.HasUnipotentComplement T U :=
  ⟨glTitsSystem (ZMod 3) 1, upperUnitriangularGroup (Fin 2) (ZMod 3),
    nontrivial_gl_fin_succ (ZMod 3) 1, hasUnipotentComplement_glTitsSystem (ZMod 3) 1⟩

/-- Domain-authentic nontrivial existential negative witness for
`PaperLib.TitsSystem.HasUnipotentComplement`. -/
theorem exists_nontrivial_not_hasUnipotentComplement :
    ∃ (T : TitsSystem (GL (Fin 2) (ZMod 3))) (U : Subgroup (GL (Fin 2) (ZMod 3))),
      Nontrivial (GL (Fin 2) (ZMod 3)) ∧ ¬ TitsSystem.HasUnipotentComplement T U :=
  ⟨glTitsSystem (ZMod 3) 1, ⊥,
    nontrivial_gl_fin_succ (ZMod 3) 1, not_hasUnipotentComplement_glTitsSystem_zmod3_bot⟩

/-- Explicit positive witness: the standard Tits system of $\mathrm{GL}_2(\mathbb{Z}/3\mathbb{Z})$
is split of characteristic $3$ with respect to its upper-unitriangular subgroup. -/
theorem isSplit_glTitsSystem_zmod3 :
    TitsSystem.IsSplit (glTitsSystem (ZMod 3) 1) 3 (upperUnitriangularGroup (Fin 2) (ZMod 3)) :=
  isSplit_glTitsSystem (ZMod 3) 3 1

/-- On $\mathrm{GL}_2(\mathbb{Z}/3\mathbb{Z})$, the diagonal torus
$H = B_2(\mathbb{Z}/3\mathbb{Z}) \cap N_2(\mathbb{Z}/3\mathbb{Z})$ fails $2$-torsion-freeness,
witnessed by $\mathrm{diag}(-1, 1) \ne I_2$ satisfying $\mathrm{diag}(-1, 1)^2 = I_2$. -/
theorem not_forall_pow_two_eq_one_glTitsSystem_zmod3 :
    ¬ ∀ t : TitsSystem.torusSubgroup (glTitsSystem (ZMod 3) 1), t ^ 2 = 1 → t = 1 := by
  intro h
  let d : Fin 2 → (ZMod 3)ˣ := fun i ↦ if i = 0 then -1 else 1
  have hd_mem : diagGL d ∈ TitsSystem.torusSubgroup (glTitsSystem (ZMod 3) 1) :=
    (glTitsSystem_torusSubgroup (ZMod 3) 1).symm ▸ mem_diagonalTorus_iff_exists_diagGL.mpr ⟨d, rfl⟩
  let t : TitsSystem.torusSubgroup (glTitsSystem (ZMod 3) 1) := ⟨diagGL d, hd_mem⟩
  have hd2 : d ^ 2 = 1 := funext fun i ↦ by by_cases hi : i = 0 <;> simp [d, hi]
  have ht2 : t ^ 2 = 1 := Subtype.ext <| by change (diagGL d) ^ 2 = 1; rw [← map_pow, hd2, map_one]
  have ht_val : diagGL d = 1 := congrArg Subtype.val (h t ht2)
  have hd_eq : d = 1 := diagGL_injective (ht_val.trans (map_one diagGL).symm)
  have h0 : (-1 : (ZMod 3)ˣ) = 1 := by
    simpa only [d, ↓reduceIte, Pi.one_apply] using congrFun hd_eq 0
  have hval : (-1 : ZMod 3).val = (1 : ZMod 3).val :=
    congrArg (fun u : (ZMod 3)ˣ ↦ (u : ZMod 3).val) h0
  rw [ZMod.val_neg_one 2, ZMod.val_one 3] at hval
  omega

/-- For **every** subgroup $U \le \mathrm{GL}_2(\mathbb{Z}/3\mathbb{Z})$, the standard Tits system
of $\mathrm{GL}_2(\mathbb{Z}/3\mathbb{Z})$ is not split at $p = 2$, because its diagonal torus
contains nontrivial $2$-torsion. -/
theorem not_isSplit_glTitsSystem_zmod3_two (U : Subgroup (GL (Fin 2) (ZMod 3))) :
    ¬ TitsSystem.IsSplit (glTitsSystem (ZMod 3) 1) 2 U :=
  fun hS ↦ not_forall_pow_two_eq_one_glTitsSystem_zmod3 fun _ ht ↦ hS.eq_one_of_pow_eq_one ht

/-- Explicit negative witness: the standard Tits system of $\mathrm{GL}_2(\mathbb{Z}/3\mathbb{Z})$
is not split of characteristic $2$ with respect to the trivial subgroup $\bot$. -/
theorem not_isSplit_glTitsSystem_zmod3_two_bot :
    ¬ TitsSystem.IsSplit (glTitsSystem (ZMod 3) 1) 2 ⊥ :=
  not_isSplit_glTitsSystem_zmod3_two ⊥

/-- Domain-authentic nontrivial existential positive witness for
`PaperLib.TitsSystem.IsSplit`. -/
theorem exists_nontrivial_isSplit :
    ∃ (T : TitsSystem (GL (Fin 2) (ZMod 3))) (U : Subgroup (GL (Fin 2) (ZMod 3))),
      Nontrivial (GL (Fin 2) (ZMod 3)) ∧ TitsSystem.IsSplit T 3 U :=
  ⟨glTitsSystem (ZMod 3) 1, upperUnitriangularGroup (Fin 2) (ZMod 3),
    nontrivial_gl_fin_succ (ZMod 3) 1, isSplit_glTitsSystem_zmod3⟩

/-- Domain-authentic nontrivial existential negative witness for
`PaperLib.TitsSystem.IsSplit`. -/
theorem exists_nontrivial_not_isSplit :
    ∃ (T : TitsSystem (GL (Fin 2) (ZMod 3))) (U : Subgroup (GL (Fin 2) (ZMod 3))),
      Nontrivial (GL (Fin 2) (ZMod 3)) ∧ ¬ TitsSystem.IsSplit T 2 U :=
  ⟨glTitsSystem (ZMod 3) 1, ⊥,
    nontrivial_gl_fin_succ (ZMod 3) 1, not_isSplit_glTitsSystem_zmod3_two_bot⟩

end GeneralLinearSplit

end PaperLib
