# **Addition World**
## Level 1: the induction tactic

```
induction n with d hd,
rw add_zero,
refl,
rw add_succ,
rw hd,
refl,


```

## Level 2: add_assoc

```
induction c with n hd,
rw add_zero,
rw add_zero,
refl,
rw add_succ,
rw add_succ,
rw add_succ,
rw hd,
refl,

```




## Level 3: succ_add

The trickiest thing about this proof (for me) was to remember to invoke induction. Also, it's important to understand how parameter passing works with the **add_succ** function. Recall **add_succ** takes two parameters, _a_ and _b_---for example **rw add_succ a,b** will rewrite **a + succ b** as **succ(a+b)**.

```
induction b with k h1,
rw add_zero,
rw add_zero,
refl,

rw add_succ (succ a) k,
rw h1,
rw add_succ a k,
refl,
```
[An early attempt prove (a+b)+c=a+(b+c).pdf](https://github.com/China-USA-Mathematics-Research-Group/ChatGPT/files/11069408/My.attempt.prove.a%2Bb.%2Bc.a%2B.b%2Bc.pdf)

Zheng, it looks like there's a "left addition" of zero. That suggests using rw zero_add (the above code also suggests this). 

## Level 4: add_comm (boss level)

```
induction b with n hd,
rw add_zero,
rw zero_add,
refl,
rw add_succ,
rw hd,
rw succ_add,
refl,
```

Here was my initial attempt: 

```
1 induction a with k h,
2 rw zero_add,
3 rw add_zero,
4 refl,
5 rw succ_add k b,
6 rw add_succ b k,
```
This resulted in the goal **succ (k + b) = succ (b + k)**. However, we haven't proved commutativity yet (in fact, that's what we're trying to prove, so I revised my work as follows (note that line 6 is added, applying the hypothesis statement). This yields the goal **succ (b + k) = succ (b + k)** which is true by virtue of reflexivity.

```
1 induction a with k h,
2 rw zero_add,
3 rw add_zero,
4 refl,
5 rw succ_add k b,
6 rw h,
7 rw add_succ b k,
8 refl,
```
It's interesting to note that our proofs are equivalent, but the steps are NOT written in the same order. I'm interested in finding a hypothesis that can be proved in two distinctly different ways, with different steps and justifications.
## Level 5: succ_eq_add_one

```
induction n with n hd,
rw zero_add,
rw one_eq_succ_zero,
refl,
rw succ_add,
rw hd,
refl,
```

Compare your solution to mine:

```
induction n with k h,
rw zero_add,
rw one_eq_succ_zero,
refl,
rw succ_add k 1,
rw h,
refl,
```

Note that the proofs are identical other than names of variables. I wonder if this is the ONLY proof that works.
## Level 6: add_right_comm

```
induction a with n hd,
rw zero_add,
rw zero_add,
induction b with n hd,
rw zero_add,
rw add_zero,
refl,
rw add_succ,
rw succ_add,
rw hd,
refl,
rw succ_add,
rw succ_add,
rw hd,
rw succ_add,
rw succ_add,
refl,
```
# **Multiplication World**
## Level 1: zero_mul
```
induction m with n hd,
rw mul_zero,
refl,
rw mul_succ,
rw hd,
rw add_zero,
refl,
```
## Level 2: mul_one
```
induction m with n hd,
rw zero_mul,
refl,
induction n with n hd,
rw one_eq_succ_zero,
rw mul_succ,
rw mul_zero,
rw zero_add,
refl,
rw one_eq_succ_zero,
rw mul_succ,
rw mul_zero,
rw zero_add,
refl,

```
## Level 3: one_mul
```
induction m with n hd,
rw mul_zero,
refl,
rw mul_succ,
rw hd,
rw succ_eq_add_one,
refl,
```
## Level 4: mul_add
```
induction b with n hd,
rw mul_zero,
rw add_zero,
rw add_zero,
refl,
rw add_succ,
rw mul_succ,
rw mul_succ,
rw hd,
rw add_assoc,
refl,

```
## Level 5: mul_assoc
```
induction c with n hd,
rw mul_zero,
rw mul_zero,
rw mul_zero,
refl,
rw mul_succ,
rw mul_succ,
rw hd,
rw mul_add,
refl,

```
## Level 6: succ_mul
```
induction b with n hd,
rw mul_zero,
rw mul_zero,
rw zero_add,
refl,
rw mul_succ,
rw hd,
rw mul_succ,
rw add_succ,
rw add_succ,
rw add_comm,
rw add_comm,
rw add_right_comm,
refl,

```
## Level 7: add_mul
```
induction a with n hd,
rw zero_mul,
rw zero_add,
rw zero_add,
refl,
rw succ_mul,
rw succ_add,
rw succ_mul,
rw hd,
rw add_right_comm,
refl,

```
## Level 8: mul_comm
```
induction b with n hd,
rw zero_mul,
rw mul_zero,
refl,
rw mul_succ,
rw succ_mul,
rw hd,
refl,
```
## Level 9: mul_left_comm
```
induction a with n hd,
rw zero_mul,
rw zero_mul,
rw mul_zero,
refl,
rw succ_mul,
rw succ_mul,
rw mul_add,
rw hd,
refl,

```
# **Power World**
## Level 1: zero_pow_zero

```
rw pow_zero,
refl,
```
## Level 2: zero_pow_succ

```
rw pow_succ,
rw mul_zero,
refl,
```
## Level 3: pow_one

```
rw one_eq_succ_zero,
rw pow_succ,
rw pow_zero,
rw one_mul,
refl,

```
## Level 4: one_pow

```
induction m with n hd,
rw pow_zero,
refl,
rw pow_succ,
rw hd,
rw one_mul,
refl,
```
## Level 5: pow_add

```
induction n with k hd,
rw pow_zero,
rw add_zero,
rw mul_one,
refl,
rw pow_succ,
rw add_succ,
rw pow_succ,
rw hd,
rw mul_assoc,
refl,

```
## Level 6: mul_pow

I have struggled a bit at end, until I see the tip at end of level 9 of Multiplication World. The tip is to use **simp**.
```
induction n with k hd,
rw pow_zero,
rw pow_zero,
rw pow_zero,
rw one_mul,
refl,
rw pow_succ,
rw hd,
rw pow_succ,
rw pow_succ,
rw mul_assoc,
rw mul_left_comm,
rw mul_comm,
rw mul_assoc,
rw mul_comm,
rw mul_comm,
rw mul_comm,
simp,

```

## Level 7: pow_pow
```
induction n with k hd,
rw pow_zero,
rw mul_zero,
rw pow_zero,
refl,
rw pow_succ,
rw hd,
rw mul_succ,
rw pow_add,
refl,

```
## Level 8: add_squared
Initially I started like this, but it hits some dead end...
```
induction a with n hd,
rw two_eq_succ_one,
rw one_eq_succ_zero,
rw pow_succ,
rw zero_add,
rw zero_pow_succ,
rw zero_add,
rw mul_zero,
rw pow_succ,
rw pow_zero,
rw one_mul,
rw pow_succ,
rw pow_succ,
rw pow_zero,
rw zero_mul,
rw one_mul,
rw add_zero,
refl,
rw succ_add,
rw two_eq_succ_one,
rw mul_succ,
rw pow_succ,
rw pow_one,
rw pow_succ,
rw pow_one,
rw pow_succ,
rw pow_one,
rw add_mul,
rw succ_mul,
rw mul_succ,
rw succ_mul,
rw mul_add,
rw add_mul,
rw add_mul,
rw mul_succ,
rw succ_mul,
rw succ_mul,
rw one_mul,
rw one_mul,
rw add_mul,
rw add_succ,
rw add_succ,
rw succ_add,
rw succ_add,
(unfinished)
```
So, after using the clue from the first three lines, I tried it again and it worked.
```
rw two_eq_succ_one,
rw one_eq_succ_zero,
repeat{rw pow_succ},
rw pow_zero,
rw pow_zero,
rw pow_zero,
rw succ_mul,
rw succ_mul,
rw zero_mul,
rw one_mul,
rw one_mul,
rw one_mul,
rw mul_add,
rw add_mul,
rw add_mul,
rw zero_add,
rw add_mul,
simp,
```
# **Function World**
## Level 1: the exact tactic
In this situation, we have sets P and Q (but Lean calls them types), and an element p of P (written p : P but meaning p∈P). We also have a function h from P to Q, and our goal is to construct an element of the set Q. It's clear what to do mathematically to solve this goal -- we can make an element of Q by applying the function h to the element p. But how to do it in Lean? There are at least two ways to explain this idea to Lean, and here we will learn about one of them, namely the method which uses the exact tactic.
```
exact h(p),
```
## Level 2: the intro tactic
To define a function X→Y we need to choose an arbitrary element x∈X and then, perhaps using x, make an element of Y. The Lean tactic for "let x∈X be arbitrary" is intro x. If your goal is P → Q then intro p will make progress.

```
intro n,
exact 3*n+4,
```
## Level 3: the have tactic

This exercise reminds me about "diagram chase" in homological algebra. I also think this could be very powerful and useful way to learn homological algebra (lots of diagrams and diagram chasing). Indeed, we can see the "maze"! The feeling (rather: various thinking paths) we get in the addition, multiplication world by using just a few tactics (induction, rw, refl) to prove things like (a+b)^2 = a^2+b^2+2*a*b now it's turn into a different representation (like the diagram) to reach the goal is perhaps not much different!(See Level 4 also, where we reverse the arrows) 
One way to get it is to use **exact**
```
exact l(j(h(p))),
```
The other way is about using **have** (Note: looks very natural to me, it's close to math)
Say you have a whole bunch of sets and functions between them, and your goal is to build a certain element of a certain set. If it helps, you can build intermediate elements of other sets along the way, using the have command. have is the Lean analogue of saying "let's define an element q∈Q by…" in the middle of a calculation. It is often not logically necessary, but on the other hand it is very convenient, for example it can save on notation, or it can break proofs or calculations up into smaller steps.
```
have q := h(p),
have t: T := j(q),
have u: U := l(t),
exact u,
```
## Level 4: the apply tactic
```
apply l,
apply j,
apply h,
exact p,
```
## Level 5: P -> (Q -> P)
We define an element of Hom(P,Hom(Q,P)). Our goal is P → X for some set X=Hom(Q,P), and if our goal is to construct a function then we almost always want to use the intro tactic from level 2, Lean's version of "let p∈P be arbitrary." 

```
intro p,
intro q,
exact p,

```
## Level 6: (P -> (Q -> P)) -> ((P -> Q) -> (P -> R))
Whatever the sets P,Q,R are, we make an element of Hom(Hom(P,Hom(Q,R)),Hom(Hom(P,Q),Hom(P,R))).
```
intro f,
intro h,
intro p,

apply f,
exact p,
apply h,
exact p,

```
It takes me some steps and efforts to understand what each tactic does. 
First, we break the implication -> (or Hom) into small steps (to understand what each "intro ??" does) 
1) "intro f" breaks the first one, f: Hom(P,Hom(Q,R)) -> Hom(Hom(P,Q),Hom(P,R))
2) "intro h" breaks the target in 1), that is Hom(Hom(P,Q),Hom(P,R)), as h: Hom(P,Q) -> Hom(P,R)
[Note also once we do "intro h", the f changes to: P -> Q -> R as keeps the domain of f.]
3) "intro p" breaks the target in 2), that is Hom(P,R), as p: P -> R (or mathematically p as an element in Hom(P,R)). 
[Note that once we do "intro p", the h changes to: P -> Q as keeps the domain of h.]
---If we understand how these steps work, it's easy now to do level 7 below. 

Now, we do "apply f" (it will be helpful to review "level 4: the apply tactic" to see how **apply** works).
What happens? Now it changes to 2 goals: 
Goal 1: p: P -> P
Goal 2: p: P -> Q
I don't find use "apply f" this step immediately obviously, but one thinks the options we have, to use "apply" tactic, since we have p: P -> R with R at end, we have only one choice here to do "apply f". 

To solve goal 1, we use "exact p" since p is now in P.
To solve goal 2, we use "apply h" since h: P -> Q, so that reverse arrow back to P, p: P -> P
we can then "exact p" to finish the goal. 

## Level 7: (P -> Q) -> ((Q -> F) -> (P -> F))
Whatever the sets P,Q,R are, we make an element of Hom(Hom(P,Q),Hom((Hom(Q,F),Hom(P,F))).
```
intro f,
intro g,
intro h,
apply g,
apply f,
exact h,

```
## Level 8: (P -> Q) -> ((Q -> empty) -> (P -> empty))
Whatever the sets P and Q are, we make an element of Hom(Hom(P,Q),Hom(Hom(Q,empty),Hom(P,empty))).
```
intros f h p,
apply h,
apply f,
exact p,

```
## Level 9: a big maze 
Interesting diagram chase!
```
intro f16,
apply f15,
apply f11,
apply f9,
apply f8,
apply f5,
apply f2,
apply f1,
apply f16,
```

# **Proposition World**
## Level 1: the exact tactic
In Lean, Propositions, like sets, are types, and proofs, like elements of sets, are terms.
We're going to learn about manipulating propositions and proofs. Fortunately, we don't need to learn a bunch of new tactics -- the ones we just learnt (exact, intro, have, apply) will be perfect.

```
exact h(p),
```
## Level 2: intro

To define an implication P⟹Q we need to choose an arbitrary proof p:P of P and then, perhaps using p, construct a proof of Q. The Lean way to say "let's assume P is true" is **intro p**, i.e., "let's assume we have a proof of P".
If your goal is to prove P → Q (i.e. that P⟹Q) then intro p, meaning "assume p is a proof of P", will make progress.
To solve the goal below, you have to come up with a function from P (thought of as the set of proofs of 
P!) to itself. 
We will stick with the convention of capital letters for propositions and small letters for proofs.

```
intro p,
exact p,
```
## Level 3: have

We should compare this level (as well as other levels 1, 2, ..., 8) with the corresponding levels in function world. Now arrows represent implications (proofs) and sets represent propositions. 
```
exact l(j(h(p))),
```
## Level 4: apply
```
apply l,
apply j,
apply h,
exact p,
```
## Level 5: P -> (Q -> P) 

```
intro f,
intro g,
exact f,

```
## Level 6: (P -> (Q -> R)) -> ((P -> Q) -> (P -> R))

```
intro f,
intro g,
intro h,
apply f,
exact h,
apply g,
exact h,
```
## Level 7: (P -> Q) -> ((Q -> R) -> (P -> R))

```
intro f,
intro g,
intro h,
apply g,
apply f,
exact h,
```
## Level 8: (P -> Q) -> (not Q -> not P)

```

rw not_iff_imp_false,
rw not_iff_imp_false,
intro f,
intro g,
intro h,
apply g,
apply f,
exact h,
```

## Level 9: a big maze
Lean's "congruence closure" tactic cc is good at mazes. 
Easiest puzzle!
```
cc,

```
# **Advanced Proposition World**
## Level 1: the split tactic
If P and Q are true, then P ∧ Q is true.
```
split,
exact p,
exact q,
```
## Level 2: the cases tactic

```
intro h,
cases h with p q,
split,
exact q,
exact p,
```
## Level 3: and_trans

```
intro f,
intro g,
split,
cases g with q r,
cases f with p q,
exact p,
cases f with p q,
cases g with q r,
exact r,

```
## Level 4: iff_trans

```
intro f,
cases f with fpq fqp,
intro g,
cases g with gqr grq,
split,
intro h,
apply gqr,
apply fpq,
exact h,
intro h,
apply fqp,
apply fpq,
apply fqp,
apply grq,
exact h,
```
## Level 5: iff_trans easter eggs

```
intros hpq hqr,
split,
intro p,
apply hqr.1,
apply hpq.1,
exact p,
intro r,
apply hpq.2,
apply hpq.1,
apply hpq.2,
apply hqr.2,
exact r,
```
## Level 6: Or, and the left and right tactics
```
intro f,
right,
exact f,
```
## Level 7: or_symm
```
intro f,
cases f with p q,
right,
exact p,
left,
exact q,
```
## Level 8: and_or_distrib_left

We know that x(y+z)=xy+xz for numbers, and this is called distributivity of multiplication over addition. The same is true for ∧ and ∨ -- in fact ∧ distributes over ∨ and ∨ distributes over ∧. 

```
split,
intro f,
cases f with p qr,
cases qr with q r,
left,
split,
exact p,
exact q,
right,
split,
exact p,
exact r,
intro f,
split,
cases f with pq pr,
cases pq with p q,
exact p,
cases pr with p r,
exact p,
cases f with pq pr,
cases pq with p q,
left,
exact q,
cases pr with p r,
right,
exact r,
```
## Level 9: exfalso and proof by contradication 
```
intro h,
rw not_iff_imp_false at h,
cases h with p q,
exfalso,
apply q,
exact p,
```

## Level 10: the law of the excluded middle

I tried the following, but couldn't finish it...
```
intro f,
intro g,
rw not_iff_imp_false at f,
rw not_iff_imp_false at f,
exfalso,
apply f,
intro h,
apply f,
intro k,
apply f,
exfalso,
apply f,
(unfinished) 
```

Then I realize, after reading the notes above, "the tools you have are not sufficient to continue". Use **by_cases** instead.
```
by_cases p: P; by_cases q: Q,
repeat{cc},
```
# **Advanced Addition World**
## Level 1: succ_inj. A function

Let's finally learn how to use succ_inj. You should know a couple of ways to prove the below -- one directly using an exact, and one which uses an apply first. But either way you'll need to use succ_inj. You can rewrite proofs of equalities. If h : A = B then rw h changes As to Bs. 

```
induction a with n hs,
induction b with k hs,
refl,
rw succ_eq_add_one,
(unfinished)


```
This is another hard one for me. I tried **rw succ_eq_add_one**, hope to rewrite the succ(a) or succ(b), but doesn't work. Directly apply **succ_inj** or **rw succ_inj** don't work either.
So I revisit the levels in function, and thought about using **have**, but after a few tries, it didn't work out.
I used the helps from the available solution. This is a level I think I should revisit back again later, at least try to use **apply**, but I don't quite see how to use it yet.
```
have h := succ_inj(hs),
exact h,
```
Question: Why/how does **have** works in the first line of the solution?

## Level 2: succ_succ_inj
```
have h_1 := succ_inj(h),
have h_2 := succ_inj(h_1),
exact h_2,
```
Other solutions are provided by the authors.
```
apply succ_inj,
apply succ_inj,
exact h,
```
OR:
```
apply succ_inj,
exact succ_inj(h),
```

OR: 
```
exact succ_inj(succ_inj(h)),
```
After seeing this last solution, I did the level 1 again, here it is:
```
exact succ_inj(hs),
```
## Level 3: succ_eq_succ_of_eq
```
intro f,
rw f,
refl,
```
## Level 4: eq_iff_succ_eq_succ

Here is an iff goal. You can split it into two goals (the implications in both directions) using the **split** tactic, which is how you're going to have to start.
```
split,
exact succ_inj,
exact succ_eq_succ_of_eq,
```

## Level 5: add_right_cancel
Don't forget that rw add_zero at h can be used to do rewriting of hypotheses rather than the goal.
I got stuck at this: 

```
intro f,
induction t with n f,
rw add_zero at f,
rw add_zero at f,
exact f,
rw add_succ at f,
rw add_succ at f,
(unfinished)
```
Here is the rest of how to finish, the issue is the last two lines. I didn't realize that.
```
intro f,
induction t with n f_1,
rw add_zero at f,
rw add_zero at f,
exact f,
rw add_succ at f,
rw add_succ at f,
have f_2 := succ_inj(f),
have f_3 := f_1(f_2),
exact f_3,
```

## Level 6: add_left_cancel
The theorem add_left_cancel is the theorem that you can cancel on the left when you're doing addition -- if t + a = t + b then a = b. There is a three-line proof which ends in exact add_right_cancel a t b (or even exact add_right_cancel _ _ _); this strategy involves changing the goal to the statement of add_right_cancel somehow.---I have not done this way yet, but I simply did it in a similar way as level 5.
```
intro f,
induction t with n f_1,
rw zero_add at f,
rw zero_add at f,
exact f,
rw succ_add at f,
rw succ_add at f,
have f_2 := succ_inj(f),
have f_3 := f_1(f_2),
exact f_3,
```
## Level 7: add_right_cancel_iff

It's sometimes convenient to have the "if and only if" version of theorems like add_right_cancel. Remember that you can use split to split an ↔ goal into the → goal and the ← goal.
exact add_right_cancel _ _ _ means "let Lean figure out the missing inputs"
```
split,
intro f,
induction t with n f_1,
rw add_zero at f,
rw add_zero at f,
exact f,
rw add_succ at f,
rw add_succ at f,
have f_2 := succ_inj(f),
have f_3 := f_1(f_2),
exact f_3,
intro f,
rw f,
refl,
```
## Level 8: eq_zero_of_add_right_eq_self

The lemma you're about to prove will be useful when we want to prove that ≤ is antisymmetric. There are some wrong paths that you can take with this one.

```
intro f,
induction a with n f_1,
rw zero_add at f,
exact f,
rw succ_add at f,
have f_2 := succ_inj(f),
have f_3 := f_1(f_2),
exact f_3,
```

## Level 9: succ_ne_zero

The symmetry tactic will turn any goal of the form R x y into R y x, if R is a symmetric binary relation (for example = or ≠). In particular, you can prove succ_ne_zero below by first using symmetry and then exact zero_ne_succ a.

```
symmetry,
exact zero_ne_succ a,
```
## Level 10: add_left_eq_zero

I have some hard time with this level. Especially after **exfalso**, I have no idea how to proceed. 

```
cases b with d,
refl,
rw add_succ at H,
exfalso,
have h_1 := succ_ne_zero(a+d),
have h_2 := h_1(H),
exact h_2,
```
## Level 11: add_right_eq_zero

```
intro H,
cases a with d,
refl,
rw succ_add at H,
exfalso,
have h_1 := succ_ne_zero(d+b),
have h_2 := h_1(H),
exact h_2,

```
## Level 12: add_one_eq_succ

```
rw succ_eq_add_one, 
refl,
```
## Level 13: ne_succ_self
This is another difficult one for me. I get to this point and lost a bit...

```
induction n with k n,
exact zero_ne_succ zero,
rw succ_eq_add_one,
rw succ_eq_add_one,
rw succ_eq_add_one at n,
(unfinished) 
```
case mynat.succ
k : mynat,
n : k ≠ k + 1
⊢ k + 1 ≠ k + 1 + 1

Below is the solution by [Adyavanapalli](https://github.com/adyavanapalli/natural-number-game-solutions)
```
cases n with k,
exact zero_ne_succ 0,
intro h_1,
have h_2 := succ_inj(h_1),
symmetry at h_2,
rw succ_eq_add_one at h_2,
have h_3 := eq_zero_of_add_right_eq_self(h_2),
rw one_eq_succ_zero at h_3,
apply succ_ne_zero 0,
exact h_3,
```

# **Advanced Multiplication World**
## Level 1: mul_pos
Recall that if b : mynat is a hypothesis and you do cases b with n, your one goal will split into two goals, namely the cases b = 0 and b = succ(n). So cases here is like a weaker version of induction (you don't get the inductive hypothesis).
1) if your goal is ⊢ X ≠ Y then intro h will give you h : X = Y and a goal of ⊢ false. This is because X ≠ Y means (X = Y) → false. Conversely if your goal is false and you have h : X ≠ Y as a hypothesis then apply h will turn the goal into X = Y.

2) if hab : succ (3 * x + 2 * y + 1) = 0 is a hypothesis and your goal is ⊢ false, then exact succ_ne_zero _ hab will solve the goal, because Lean will figure out that _ is supposed to be 3 * x + 2 * y + 1.

Theorem. The product of two non-zero natural numbers is non-zero.
I tried up to this point, and not sure what to do.
```
cases b with n,
intro h,
intro f,
intro g,
cases a with k,
rw zero_mul at g,
(unfinished)
```
3 goals
f h : 0 ≠ 0,
g : 0 = 0
⊢ false

So I reviewed the level 10 in the Advanced Addition World, find the following helpful:
```
have g_1 := f(g),
exact g_1,
```
Keep trying, I get this far: 
```
cases b with n,
intro h,
intro f,
intro g,
cases a with k,
rw zero_mul at g,
have g_1 := f(g),
exact g_1,
rw mul_zero at g,
have g_1 := f(g),
exact g_1,
intro f,
intro g,
intro h,
rw mul_succ at h,
(unfinished)
```
case mynat.succ
a n : mynat,
f : a ≠ 0,
g : succ n ≠ 0,
h : a * succ n = 0
⊢ false

After some more tries, I get to:
```
cases b with n,
intro h,
intro f,
intro g,
cases a with k,
rw zero_mul at g,
have g_1 := f(g),
exact g_1,
rw mul_zero at g,
have g_1 := f(g),
exact g_1,
intro f,
intro g,
intro h,
apply g,
cases a with k,
rw zero_mul at h,
have g_1 := f(h),
exfalso,
exact g_1,
```
case mynat.succ
n : mynat,
g : succ n ≠ 0,
k : mynat,
f : succ k ≠ 0,
h : succ k * succ n = 0
⊢ succ n = 0

Finally, I figured it out!!!
```
cases b with n,
intro h,
intro f,
intro g,
cases a with k,
rw zero_mul at g,
have g_1 := f(g),
exact g_1,
rw mul_zero at g,
have g_1 := f(g),
exact g_1,
intro f,
intro g,
intro h,
apply g,
cases a with k,
rw zero_mul at h,
have g_1 := f(h),
exfalso,
exact g_1,
rw succ_mul at h,
rw add_comm at h,
exact add_right_eq_zero(h),
```
## Level 2: eq_zero_or_eq_zero_of_mul_eq_zero

I first did this: 
```
left,
cases b with n,
cases a with m,
refl,
(unfinished)
```
It gives:
2 goals
case mynat.succ
m : mynat,
h : succ m * 0 = 0
⊢ succ m = 0
 
case mynat.succ
a n : mynat,
h : a * succ n = 0
⊢ a = 0

Then I thought it for a while, it doesn't seem to work. I tried another:
```
cases b with n, 
right,
rw mul_zero at h,
exact h,
(unfinished)
```
It now gives:
case mynat.succ
a n : mynat,
h : a * succ n = 0
⊢ a = 0 ∨ succ n = 0

So I kill it with:
```
cases b with n, 
right,
rw mul_zero at h,
exact h,
rw mul_succ at h,
rw add_comm at h,
left,
exact add_right_eq_zero(h),
```
## Level 3: mul_eq_zero_iff

Now you have eq_zero_or_eq_zero_of_mul_eq_zero this is pretty straightforward.

**Theorem**. ab=0, if and only if at least one of a or b is equal to zero.

I first tried:
```
split,
intro h,
```
It gives 
2 goals
a b : mynat,
h : a * b = 0
⊢ a = 0 ∨ b = 0
 
a b : mynat
⊢ a = 0 ∨ b = 0 → a * b = 0

But I was not sure what to do to use **eq_zero_or_eq_zero_of_mul_eq_zero** (proved in level 2) to finish the first goal.  
So I kill the first goal by repeating the proof of level 2. Then I got stuck again at this:

```
split,
intro h,
cases b with n,
right,
rw mul_zero at h,
exact h,
rw mul_succ at h,
left,
rw add_comm at h,
exact add_right_eq_zero(h),
intro h,
cases h with p q,
(unfinished)
```
2 goals
case or.inl
a b : mynat,
p : a = 0
⊢ a * b = 0
 
case or.inr
a b : mynat,
q : b = 0
⊢ a * b = 0

But, I finished it with **simp**!!! Happy ending.

```
split,
intro h,
cases b with n,
right,
rw mul_zero at h,
exact h,
rw mul_succ at h,
left,
rw add_comm at h,
exact add_right_eq_zero(h),
intro h,
cases h with p q,
rw p,
simp,
rw q,
simp,
```
## Level 4: mul_left_cancel

**Theorem**. If a≠0, b and c are natural numbers such that ab=ac, then b=c.

I start with:
```
intro h,
cases a with n at h,
rw zero_mul at h,
rw zero_mul at h,
```
2 goals
b c : mynat,
ha : 0 ≠ 0,
h : 0 = 0
⊢ b = c
 
case mynat.succ
b c n : mynat,
ha : succ n ≠ 0,
h : succ n * b = succ n * c
⊢ b = c

For the first goal, I mimic the level 1 proof, solved it with:
```
intro h,
cases a with n at h,
rw zero_mul at h,
rw zero_mul at h,
have f := ha(h),
exfalso,
exact f,
```
To solve the second goal, then I did this, then it seems to go into a bad loop:
```
intro h,
cases a with n at h,
rw zero_mul at h,
rw zero_mul at h,
have f := ha(h),
exfalso,
exact f,
rw succ_mul at h,
rw succ_mul at h,
cases n with k at h,
rw zero_mul at h,
rw zero_add at h,
rw zero_mul at h,
rw zero_add at h,
exact h,
rw succ_mul at h,
rw succ_mul at h,
(unfinished)
```

case mynat.succ
b c k : mynat,
ha : succ (succ k) ≠ 0,
h : k * b + b + b = k * c + c + c
⊢ b = c

I tried the following:
```
intro h,
cases a with n at h,
rw zero_mul at h,
rw zero_mul at h,
have f := ha(h),
exfalso,
exact f,
cases c with k,
rw mul_zero at h,
rw succ_mul at h,
rw add_comm at h,
exact add_right_eq_zero(h),
(unfinished)
```
Get me up to: 

case mynat.succ
b n : mynat,
ha : succ n ≠ 0,
k : mynat,
h : succ n * b = succ n * succ k
⊢ b = succ k

But I don't know how to work it out, so I did another:
```
induction c with d hd generalizing b,
cases b with k,
intro h,
refl,
intro p,
induction a with m,
rw zero_mul at p,
rw zero_mul at p,
have p_1 := ha(p),
exfalso,
exact p_1,
(unfinished)
```
2 goals
case mynat.succ
k m : mynat,
a_ih : m ≠ 0 → m * succ k = m * 0 → succ k = 0,
ha : succ m ≠ 0,
p : succ m * succ k = succ m * 0
⊢ succ k = 0
 
case mynat.succ
a : mynat,
ha : a ≠ 0,
d : mynat,
hd : ∀ (b : mynat), a * b = a * d → b = d,
b : mynat
⊢ a * b = a * succ d → b = succ d

I went back to level 5 of Advanced Addition World, where we try to prove **add_right_cancel**. Try to see if there is any idea useful I could borrow from.
In particular, after a few tactics, in that proof, we arrive 
case mynat.succ
a b n : mynat,
f_1 : a + n = b + n → a = b,
f : a + succ n = b + succ n
⊢ a = b

Tried something:
```
induction c with d hd generalizing b,
cases b with k,
intro h,
refl,
intro p,
induction a with m,
rw zero_mul at p,
rw zero_mul at p,
have p_1 := ha(p),
exfalso,
exact p_1,
rw mul_zero at p,
apply a_ih,
intro q,
```
More goals appear :(

3 goals
k m : mynat,
a_ih : m ≠ 0 → m * succ k = m * 0 → succ k = 0,
ha : succ m ≠ 0,
p : succ m * succ k = 0,
q : m = 0
⊢ false
 
k m : mynat,
a_ih : m ≠ 0 → m * succ k = m * 0 → succ k = 0,
ha : succ m ≠ 0,
p : succ m * succ k = 0
⊢ m * succ k = m * 0
 
case mynat.succ
a : mynat,
ha : a ≠ 0,
d : mynat,
hd : ∀ (b : mynat), a * b = a * d → b = d,
b : mynat
⊢ a * b = a * succ d → b = succ d

I didn't get anywhere with above. So, I tried it again from the beginning. So far, 
```
induction c with d hd generalizing b,
induction b with n hd,
intro h,
rw mul_zero at h,
exact h,
intro h,
induction a with k,
rw zero_mul at h,
rw zero_mul at h,
have h_1 := ha(h),
exfalso,
exact h_1,
rw succ_mul at h,
rw mul_zero at h,
rw add_comm at h,
exact add_right_eq_zero(h),
```
case mynat.succ
a : mynat,
ha : a ≠ 0,
d : mynat,
hd : ∀ (b : mynat), a * b = a * d → b = d,
b : mynat
⊢ a * b = a * succ d → b = succ d

The solution deserves some remarks. I bold the tactics that have been overlooked. 

```
induction c with d hd generalizing b,
rw mul_zero a,
intro h,
**rw mul_eq_zero_iff at h**,
cases h with a b,
exfalso,
exact ha(a),
exact b,
intro h_1,
**cases b**,
rw mul_zero at h_1,
symmetry at h_1,
**rw mul_eq_zero_iff a(succ d) at h_1**,
cases h_1,
exfalso,
exact ha(h_1),
symmetry,
exact h_1,
**apply succ_eq_succ_of_eq**,
rw mul_succ at h_1,
rw mul_succ at h_1,
**rw add_right_cancel_iff at h_1**,
have h_2 := hd(b),
exact h_2(h_1),
```
# **Inequality World**
## Level 1: the use tactic

If you really want to change an a ≤ b to ∃ c, b = a + c then you can do so with rw le_iff_exists_add:

le_iff_exists_add (a b : mynat) :
  a ≤ b ↔ ∃ (c : mynat), b = a + c
But because a ≤ b is defined as ∃ (c : mynat), b = a + c, you do not need to rw le_iff_exists_add, you can just pretend when you see a ≤ b that it says ∃ (c : mynat), b = a + c. 

A new construction like ∃ means that we need to learn how to manipulate it. There are two situations. Firstly we need to know how to solve a goal of the form ⊢ ∃ c, ..., and secondly we need to know how to use a hypothesis of the form ∃ c, ....

if you are lazy you can just use the ring tactic, which is a powerful AI which will solve any equality in algebra which can be proved using the standard rules of addition and multiplication. 
```
--rw le_iff_exists_add,
use 1,
exact add_comm 1 x,

```
## Level 2: le_refl

The ≤ relation is reflexive. In other words, if x is a natural number, then x≤x.
```
use 0,
rw add_zero,
refl,
```
## Level 3: le_refl

```
intro f,
rw le_iff_exists_add at f,
cases f with c fc,
cases c,
use 1,
rw add_zero at fc,
rw add_one_eq_succ,
rw succ_eq_succ_iff,
exact fc,
rw add_succ at fc,
use succ c+1,
rw succ_add,
rw add_succ,
rw fc,
rw add_one_eq_succ,
rw add_succ,
refl,
```
## Level 4: zero_le

For all naturals a, 0≤a.
```
use a,
rw zero_add,
refl,
```


## Level 5: le_trans

≤ is transitive. 

Another straightforward one. But I don't find it easy at all!!!

The solution below again I learned from other. The trick is to use **cases hab** and **cases hbc**.
```
cases hab with k h,
cases hbc with p q,
rw q,
rw h,
use k+p,
rw add_assoc,
refl,
```

## Level 6: le_antisymm

In Advanced Addition World you proved

eq_zero_of_add_right_eq_self (a b : mynat) : a + b = a → b = 0.

This might be useful in this level.

Another tip: if you want to create a new hypothesis, you can use the have tactic. For example, if you have a hypothesis hd : a + (c + d) = a and you want a hypothesis h : c + d = 0 then you can write

have h := eq_zero_of_add_right_eq_self hd,

≤ is antisymmetric. 

```
cases hab with k h,
cases hba with p q,
rw q at h,
symmetry at h,
rw add_assoc at h,
have t :=eq_zero_of_add_right_eq_self h,
have s :=add_right_eq_zero t,
symmetry at q,
rw s at q,
rw add_zero at q,
symmetry,
exact q,

```
## Level 7: le_zero

We proved add_right_eq_zero back in advanced addition world. Remember that you can do things like have h2 := add_right_eq_zero h1 if h1 : a + c = 0.

For all naturals a, if a≤0 then a=0.
```
cases h with k h,
symmetry at h,
have p := add_right_eq_zero h,
exact p,
```
Again, the tricky thing here for me is to start with **cases**. Then we can apply **have**.


## Level 8: succ_le_succ

For all naturals a and b, if a≤b, then succ(a)≤ succ(b).
```
cases h with p q,
use p,
rw succ_add,
rw q,
refl,
```

## Level 9: le_total 
Try to prove
a b : mynat
⊢ a ≤ b ∨ b ≤ a


After a few steps, I ended at: 

```
cases a,
cases b,
simp,
rw succ_eq_add_one,
use b+1,
rw zero_add,
refl,
rw succ_eq_add_one,
```
case mynat.succ
b a : mynat
⊢ a + 1 ≤ b ∨ b ≤ a + 1


```
revert a,
induction b with k h,
intro a,
right,
exact zero_le a,
intro a,
cases a with p q,
left,
exact zero_le(succ k),
cases h p,
left,
apply succ_le_succ p k,
exact h_1,
right,
apply succ_le_succ k p,
exact h_1,

```
## Level 10: le_succ_self 
Can you find the two-line proof? 
```
use 1,
exact succ_eq_add_one(a),
```


## Level 11: add_le_add_right,

If you're faced with a goal of the form for all t, ..., then the next line is "so let t be arbitrary". The way to do this in Lean is intro t.
a b : mynat
⊢ a ≤ b → ∀ (t : mynat), a + t ≤ b + t
```
intro t,
induction t with n,
rw t_h,
intro t,
use n,
rw add_right_comm,
refl,
```
## Level 12: le_of_succ_le_succ


a b : mynat
⊢ succ a ≤ succ b → a ≤ b

```
intro f,
cases f with h k,
rw succ_add at k,
rw succ_inj(k), 
use h,
refl,
```

## Level 13: not_succ_le_self


For all naturals a, succ(a) is not at most a.

```
intro h,
cases h with p q,
rw succ_add at q,
induction a with n,
rw zero_add at q,
have r := zero_ne_succ(p),
exact r(q),
(unfinished)
```
case mynat.succ
p n : mynat,
a_ih : n = succ (n + p) → false,
q : succ n = succ (succ n + p)
⊢ false
```
intro h,
cases h with p q,
rw succ_add at q,
induction a with n,
rw zero_add at q,
have r := zero_ne_succ(p),
exact r(q),
apply a_ih,
rw succ_add at q,
exact succ_inj(q),
```

## Level 14: add_le_add_left

First, I did something like this: 

```
induction t with n,
rw zero_add,
rw zero_add,
exact h,
rw succ_add,
rw succ_add,
(unfinished)
```
case mynat.succ
a b : mynat,
h : a ≤ b,
n : mynat,
t_ih : n + a ≤ n + b
⊢ succ (n + a) ≤ succ (n + b)

I didn't see how this would work out: I tried to create a new hypothesis like n+a <= n+b, so I can use that to finish the goal, but I don't find a way.
So I redid something like: 
```
induction a with n,
cases h with p q,
use p,
rw q,
rw add_assoc,
refl,
(unfinished)
```
It ends up as
case mynat.succ
b t n : mynat,
a_ih : n ≤ b → t + n ≤ t + b,
h : succ n ≤ b
⊢ t + succ n ≤ t + b

Finally I solved it with another start! 
```
cases t with p q,
rw zero_add,
rw zero_add,
exact h,
rw succ_add,
rw succ_add,
cases p with q s,
rw zero_add,
rw zero_add,
cases h with k s,
use k,
rw succ_add,
rw s,
refl,
rw succ_add,
rw succ_add,
cases h with k s,
use k,
rw succ_add,
rw succ_add,
rw s,
rw add_assoc,
refl,
```

## Level 15: introducing <

To get the remaining collectibles in this world, we need to give a definition of <. By default, the definition of a < b in Lean, once ≤ is defined, is this:

a < b := a ≤ b ∧ ¬ (b ≤ a)

. But a much more usable definition would be this:

a < b := succ(a) ≤ b

. Let's prove that these two definitions are the same

I first tried something like:
```
intro h,
cases h with k h,
cases k with p q,
cases p,
rw add_zero at q,
(unfinished)
```
resulting
2 goals
a b : mynat,
h : ¬b ≤ a,
q : b = a
⊢ succ a ≤ b
 
case mynat.succ
a b : mynat,
h : ¬b ≤ a,
p : mynat,
q : b = a + succ p
⊢ succ a ≤ b

I did not realize use **apply h3** will help change the goal. The rest is not very hard.
```
intro h,
cases h with h1 h3,
cases h1 with k1 h5,
cases k1 with k2 h6,
exfalso,
rw add_zero at h5,
apply h3,
use 0,
rw add_zero,
symmetry,
exact h5,
use k2,
rw succ_add,
rw h5,
rw add_succ,
refl,
```
## Level 16: equivalence of two definitions of <

I have some hard time with this goal:
a b : mynat,
h : succ a ≤ b
⊢ ¬b ≤ a

```
intro h,
split,
cases h with k1 k2,
rw k2,
use succ(k1),
rw succ_add,
rw add_succ,
refl,
intro k,
cases h with k1 k2,
rw k2 at k,
cases k with k3 k4,
(unfinished)
```
End up at:

a b k1 : mynat,
k2 : b = succ a + k1,
k3 : mynat,
k4 : a = succ a + k1 + k3
⊢ false
