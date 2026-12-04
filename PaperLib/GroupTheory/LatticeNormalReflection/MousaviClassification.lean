module

public import PaperLib.GroupTheory.LatticeNormalReflection.MousaviConverse
public import PaperLib.GroupTheory.LatticeNormalReflection.MousaviNonnilpotent
public import PaperLib.GroupTheory.LatticeNormalReflection.MousaviPGroup
public import PaperLib.GroupTheory.LatticeNormalReflection.MousaviTwoConverse

/-!
# Mousavi's Classification of Finite Groups with $\gamma(G) = 2$

This module combines the converse evaluations (`MousaviConverse`, `MousaviTwoConverse`), the
non-nilpotent and composite-nilpotent classifications (`MousaviNonnilpotent`), and the finite
$p$-group classification (`MousaviPGroup`) to prove **Mousavi's Theorem (1999)** characterizing all
finite groups with exactly two conjugacy classes of non-normal subgroups
($\gamma(G) = \mathrm{nonNormalConjClassCount}(G) = 2$).

## Main declarations

- `Group.nonNormalConjClassCount_eq_two_iff`: complete eight-branch characterization of finite
  groups with $\gamma(G) = 2$ (combining $n = 2$ and $n \ge 3$ in the split metacyclic $2$-group
  family $M(2^n, 4, 1 + 2^{n-1})$).
- `Group.nonNormalConjClassCount_eq_two_iff_nine_families`: equivalent nine-branch formulation
  separating $n = 2$ ($\mathbb{Z}_4 \rtimes_{-1} \mathbb{Z}_4$) from $n \ge 3$
  ($\mathbb{Z}_{2^n} \rtimes_{1 + 2^{n-1}} \mathbb{Z}_4$), matching the nine-item enumeration of
  Mousavi (1999) and Lazorec–Tărnăuceanu (2018).
- `Group.nonNormalConjClassCount_dihedralGroup_four_witness`: concrete $2$-group witness
  $\gamma(D_4) = 2$.
- `Group.nonNormalConjClassCount_alternatingGroup_four_witness`: concrete non-nilpotent witness
  $\gamma(A_4) = 2$.

## Source correspondence

- Mousavi (1999), *On finite groups with few non-normal subgroups*, Comm. Algebra 27 (1999),
  3143–3151.
- Lazorec & Tărnăuceanu (2018), *Finite groups with two relative subgroup commutativity degrees*
  (`arXiv:1801.09133`), Theorem 2.2.
-/

@[expose] public section

namespace Group

section MousaviClassification

variable {G : Type*} [Group G]

/-- **Mousavi's Theorem (1999)**: a finite group $G$ has exactly two conjugacy classes of
non-normal subgroups ($\gamma(G) = \mathrm{nonNormalConjClassCount}(G) = 2$) if and only if $G$ is
isomorphic to one of:
1. $A_4 = \mathrm{alternatingGroup}\ (\mathrm{Fin}\ 4)$;
2. $\mathrm{SplitMetacyclicGroup}\ q\ (p^n)\ u\ hu$ with primes $p, q$, $n \ge 2$, and
   $u \in (\mathbb{Z}/q\mathbb{Z})^\times$ of order $p^2$;
3. $\mathrm{SplitMetacyclicGroup}\ r\ (p^n)\ u\ hu \times
   \mathrm{Multiplicative}\ (\mathbb{Z}/q\mathbb{Z})$
   with primes $p, q, r$, $p \neq q$, $q \neq r$, $n \ge 1$, and
   $u \in (\mathbb{Z}/r\mathbb{Z})^\times$ of order $p$;
4. $\mathrm{SplitMetacyclicGroup}\ (q^2)\ (p^n)\ u\ hu$ with distinct primes $p, q$, $n \ge 1$,
   and $u \in (\mathbb{Z}/q^2\mathbb{Z})^\times$ of order $p$;
5. $\mathrm{ModularMaximalCyclicGroup}\ p\ k \times
   \mathrm{Multiplicative}\ (\mathbb{Z}/q\mathbb{Z})$
   with distinct primes $p, q$ and $k \in \mathbb{N}$ with $p \neq 2 \lor 0 < k$;
6. $\mathrm{DihedralGroup}\ 4$ ($D_8$, order $8$);
7. $\mathrm{QuaternionGroup}\ 4$ ($Q_{16}$, order $16$);
8. $\mathrm{SplitMetacyclicGroup}\ (2^n)\ 4\ u\ hu$ with $n \ge 2$ and
   $u = 1 + 2^{n-1} \in (\mathbb{Z}/2^n\mathbb{Z})^\times$ (covering
   $\mathbb{Z}_4 \rtimes_{-1} \mathbb{Z}_4$ at $n = 2$ and
   $\mathbb{Z}_{2^n} \rtimes_{1 + 2^{n-1}} \mathbb{Z}_4$ for $n \ge 3$). -/
theorem nonNormalConjClassCount_eq_two_iff [Finite G] :
    nonNormalConjClassCount G = 2 ↔
      Nonempty (G ≃* alternatingGroup (Fin 4)) ∨
      (∃ p q n, p.Prime ∧ q.Prime ∧ 2 ≤ n ∧ ∃ (u : (ZMod q)ˣ), orderOf u = p ^ 2 ∧
        ∃ (hu : u ^ (p ^ n) = 1), Nonempty (G ≃* SplitMetacyclicGroup q (p ^ n) u hu)) ∨
      (∃ p q r n, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ q ≠ r ∧ 1 ≤ n ∧
        ∃ (u : (ZMod r)ˣ), orderOf u = p ∧ ∃ (hu : u ^ (p ^ n) = 1),
          Nonempty (G ≃* SplitMetacyclicGroup r (p ^ n) u hu × Multiplicative (ZMod q))) ∨
      (∃ p q n, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 1 ≤ n ∧
        ∃ (u : (ZMod (q ^ 2))ˣ), orderOf u = p ∧ ∃ (hu : u ^ (p ^ n) = 1),
          Nonempty (G ≃* SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu)) ∨
      (∃ p q k, p.Prime ∧ q.Prime ∧ p ≠ q ∧ (p ≠ 2 ∨ 0 < k) ∧
        Nonempty (G ≃* ModularMaximalCyclicGroup p k × Multiplicative (ZMod q))) ∨
      Nonempty (G ≃* DihedralGroup 4) ∨
      Nonempty (G ≃* QuaternionGroup 4) ∨
      (∃ (n : ℕ) (_ : 2 ≤ n) (u : (ZMod (2 ^ n))ˣ)
        (_ : (u : ZMod (2 ^ n)) = 1 + (2 : ZMod (2 ^ n)) ^ (n - 1)) (hu : u ^ 4 = 1),
        Nonempty (G ≃* SplitMetacyclicGroup (2 ^ n) 4 u hu)) := by
  constructor
  · intro hγ
    by_cases hnil : IsNilpotent G
    · by_cases hp : ∃ p : ℕ, p.Prime ∧ IsPGroup p G
      · obtain ⟨p, hp_prime, hp_grp⟩ := hp
        rcases mousavi_of_isPGroup hp_prime hp_grp hγ with hd8 | hq16 | hmet
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hd8)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq16))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hmet))))))
      · push Not at hp
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (mousavi_of_isNilpotent_not_isPGroup hγ hnil hp)))))
    · rcases mousavi_of_not_isNilpotent hγ hnil with ha4 | ht2 | ht3 | ht4
      · exact Or.inl ha4
      · exact Or.inr (Or.inl ht2)
      · exact Or.inr (Or.inr (Or.inl ht3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ht4)))
  · rintro (h | ⟨p, q, n, hp, hq, hn, u, hu_ord, hu, ⟨e⟩⟩ |
        ⟨p, q, r, n, hp, hq, hr, hpq, hqr, hn, u, hu_ord, hu, ⟨e⟩⟩ |
        ⟨p, q, n, hp, hq, hpq, _, u, hu_ord, hu, ⟨e⟩⟩ |
        ⟨p, q, k, hp, hq, hpq, hk, ⟨e⟩⟩ | h | h | ⟨n, hn, u, hu_val, hu, ⟨e⟩⟩)
    · rcases h with ⟨e⟩
      rw [nonNormalConjClassCount_congr e]
      exact nonNormalConjClassCount_alternatingGroup_four
    · rw [nonNormalConjClassCount_congr e]
      exact nonNormalConjClassCount_splitMetacyclic_prime_pow_sq hp hq hn hu_ord hu
    · rw [nonNormalConjClassCount_congr e]
      exact nonNormalConjClassCount_splitMetacyclic_prod_zmod hp hq hr hpq hqr hn hu_ord hu
    · rw [nonNormalConjClassCount_congr e]
      exact nonNormalConjClassCount_splitMetacyclic_prime_sq hp hq hpq hu_ord hu
    · rw [nonNormalConjClassCount_congr e]
      exact nonNormalConjClassCount_modularMaximalCyclic_prod_zmod hp hq hpq hk
    · rcases h with ⟨e⟩
      rw [nonNormalConjClassCount_congr e]
      exact nonNormalConjClassCount_dihedralGroup_four
    · rcases h with ⟨e⟩
      rw [nonNormalConjClassCount_congr e]
      exact nonNormalConjClassCount_quaternionGroup_four
    · rw [nonNormalConjClassCount_congr e]
      exact nonNormalConjClassCount_splitMetacyclic_two_pow_four hn hu_val hu

/-- Nine-family formulation of **Mousavi's Theorem (1999)** separating $n = 2$
(`SplitMetacyclicGroup 4 4 (-1) _`, i.e. $\mathbb{Z}_4 \rtimes_{-1} \mathbb{Z}_4$) from $n \ge 3$
(`SplitMetacyclicGroup (2 ^ n) 4 u hu` with $u = 1 + 2^{n-1}$), in exact one-to-one correspondence
with the nine items of Mousavi (1999) and Lazorec–Tărnăuceanu (2018):
1. $A_4$;
2. $\mathbb{Z}_q \rtimes \mathbb{Z}_{p^n}$ ($n \ge 2$, $\mathrm{ord}(u) = p^2$);
3. $(\mathbb{Z}_r \rtimes \mathbb{Z}_{p^n}) \times \mathbb{Z}_q$ ($p \neq q$, $q \neq r$,
   $n \ge 1$, $\mathrm{ord}(u) = p$);
4. $\mathbb{Z}_{q^2} \rtimes \mathbb{Z}_{p^n}$ ($p \neq q$, $n \ge 1$, $\mathrm{ord}(u) = p$);
5. $\mathrm{Mod}_{p, k} \times \mathbb{Z}_q$ ($p \neq q$, $p \neq 2 \lor 0 < k$);
6. $\mathbb{Z}_4 \rtimes_{-1} \mathbb{Z}_4$;
7. $Q_{16}$;
8. $\mathbb{Z}_{2^n} \rtimes_{1 + 2^{n-1}} \mathbb{Z}_4$ ($n \ge 3$);
9. $D_8$. -/
theorem nonNormalConjClassCount_eq_two_iff_nine_families [Finite G] :
    nonNormalConjClassCount G = 2 ↔
      Nonempty (G ≃* alternatingGroup (Fin 4)) ∨
      (∃ p q n, p.Prime ∧ q.Prime ∧ 2 ≤ n ∧ ∃ (u : (ZMod q)ˣ), orderOf u = p ^ 2 ∧
        ∃ (hu : u ^ (p ^ n) = 1), Nonempty (G ≃* SplitMetacyclicGroup q (p ^ n) u hu)) ∨
      (∃ p q r n, p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≠ q ∧ q ≠ r ∧ 1 ≤ n ∧
        ∃ (u : (ZMod r)ˣ), orderOf u = p ∧ ∃ (hu : u ^ (p ^ n) = 1),
          Nonempty (G ≃* SplitMetacyclicGroup r (p ^ n) u hu × Multiplicative (ZMod q))) ∨
      (∃ p q n, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 1 ≤ n ∧
        ∃ (u : (ZMod (q ^ 2))ˣ), orderOf u = p ∧ ∃ (hu : u ^ (p ^ n) = 1),
          Nonempty (G ≃* SplitMetacyclicGroup (q ^ 2) (p ^ n) u hu)) ∨
      (∃ p q k, p.Prime ∧ q.Prime ∧ p ≠ q ∧ (p ≠ 2 ∨ 0 < k) ∧
        Nonempty (G ≃* ModularMaximalCyclicGroup p k × Multiplicative (ZMod q))) ∨
      Nonempty (G ≃* SplitMetacyclicGroup 4 4 (-1 : (ZMod 4)ˣ) (by decide)) ∨
      Nonempty (G ≃* QuaternionGroup 4) ∨
      (∃ (n : ℕ) (_ : 3 ≤ n) (u : (ZMod (2 ^ n))ˣ)
        (_ : (u : ZMod (2 ^ n)) = 1 + (2 : ZMod (2 ^ n)) ^ (n - 1)) (hu : u ^ 4 = 1),
        Nonempty (G ≃* SplitMetacyclicGroup (2 ^ n) 4 u hu)) ∨
      Nonempty (G ≃* DihedralGroup 4) := by
  rw [nonNormalConjClassCount_eq_two_iff]
  constructor
  · rintro (h1 | h2 | h3 | h4 | h5 | hd8 | hq16 | ⟨n, hn, u, hu_val, hu, ⟨e⟩⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hd8)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq16))))))
    · rcases eq_or_lt_of_le hn with rfl | hgt
      · have hu_eq : u = (-1 : (ZMod 4)ˣ) := by
          apply Units.ext
          rw [Units.val_neg, Units.val_one]
          have h3 : (1 : ZMod 4) + (2 : ZMod 4) ^ (2 - 1) = -1 := by decide
          exact hu_val.trans h3
        subst hu_eq
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨n, hgt, u, hu_val, hu, ⟨e⟩⟩)))))))
  · rintro (h1 | h2 | h3 | h4 | h5 | hz4 | hq16 | ⟨n, hn, u, hu_val, hu, he⟩ | hd8)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨2, le_rfl, (-1 : (ZMod 4)ˣ), by decide, by decide, hz4⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hq16))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨n, by omega, u, hu_val, hu, he⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hd8)))))

/-- Concrete $2$-group witness of Mousavi's classification: $\gamma(D_4) = 2$. -/
theorem nonNormalConjClassCount_dihedralGroup_four_witness :
    nonNormalConjClassCount (DihedralGroup 4) = 2 :=
  nonNormalConjClassCount_eq_two_iff.mpr <|
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨MulEquiv.refl _⟩)))))

/-- Concrete non-nilpotent witness of Mousavi's classification: $\gamma(A_4) = 2$. -/
theorem nonNormalConjClassCount_alternatingGroup_four_witness :
    nonNormalConjClassCount (alternatingGroup (Fin 4)) = 2 :=
  nonNormalConjClassCount_eq_two_iff.mpr <| Or.inl ⟨MulEquiv.refl _⟩

end MousaviClassification

end Group
