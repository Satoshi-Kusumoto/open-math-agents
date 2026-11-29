# Governor deficits in Erdős–Graham witness windows

A witness for parameter $k$ is an integer $n>k$ for which $\prod_{j=0}^{k}(n-j)$ divides $B(n)=\binom{2n}{n}$. A positive integer $m$ is a *governor* if $m\mid B(m)$. The distinction matters because the window uses $B(n)$ for every term, while the individual governor test uses $B(m)$.

Carl Pomerance introduced the governor set and compared the individual divisibility tests at a fixed shift in Theorem 4. Justin Dehorty formalized a small-prime barrier for witness searches and reported that in verified non-governor examples for $k=2,3,4$ a failing block term failed at “exactly one barrier prime” and the deficit was “exactly 1.” He named the resulting proposal the *Unit Deficit Conjecture*. The examples and the proposed extension have different scopes. In particular, the project's near-miss scanner studies windows having exactly one non-governor. [Pomerance, §7 and Theorem 4](https://math.dartmouth.edu/~carlp/catalan4.pdf#page=10) · [Dehorty's conjecture, fixed version](https://github.com/jdehorty/erdos396/blob/af4f36726b90aa3845167eb03403bfd01b71ec8a/docs/formal_verification_rationale.md#L229-L237) · [Description of the scanner](https://github.com/jdehorty/erdos396/blob/af4f36726b90aa3845167eb03403bfd01b71ec8a/docs/formal_verification_rationale.md#L136-L140)

The unit-size conclusion holds at the rightmost non-governor and at every term when $k\le4$. At $k=5$ the largest deficit can reach two. The prime-uniqueness conclusion can fail even if the window has exactly one non-governor and $k=3$. This is the smallest parameter at which two primes can fail at the same term.

## A sharp bound

Write $s_p(t)=v_p(B(t))$ and $D_p(t)=\max(0,v_p(t)-s_p(t))$. For every prime $p$ and every term $m$ in a witness window $[n-k,n]$,

$$
D_p(m)\le \#\{t\in[m,n]:s_p(t)<v_p(t)\}.
$$

If $D_p(m)\ge2$, then $p$ is odd and $p^{v_p(m)}\le2(n-m)$. There is a specific larger term $m'=m+p^{v_p(m)-1}\le n$ with $s_p(m')=s_p(m)$ and $v_p(m')=v_p(m)-1$. The first example below attains the counting bound. It also attains the least possible $k$ for a deficit of two, since an odd prime square is at least nine. [General Lean proof](lean/GovernorDeficit.lean)

**Proof.** Set $i=n-m$, $a=v_p(m)$ and $f_p(i)=v_p(i!)$. The window contains $m(m+1)\cdots(m+i)=m\,i!\binom{m+i}{i}$, giving $a+f_p(i)\le s_p(n)$.

For every prime $p$, Kummer's formula gives $s_p(i)\le\lfloor\log_p(2i)\rfloor$ for $i>0$. Put $q=\lfloor i/p\rfloor$. Since $2(q+1)\le p^{q+1}$, we have $2i<p^{q+2}$ and hence $s_p(i)\le q+1\le f_p(i)+1$. The same bound holds at $i=0$.

Suppose $2i<p^a$. The low digits of $i$ and $2i$ fit below the $a$ trailing zero digits of $m$ and $2m$. Kummer's formula gives
$s_p(m+i)=s_p(m)+s_p(i)$. The demand inequality then yields $a\le s_p(m)+1$. For $p=2$, Legendre's formula gives $s_2(t)+f_2(t)=t$. Since $(m+i)!$ is divisible by $m!i!$, one has $s_2(m+i)\le s_2(m)+s_2(i)$ for *all* $i$. The same conclusion follows.

It remains to treat $a\ge s_p(m)+2$. The preceding argument gives $p\ge3$ and $2i\ge p^a$. Thus $p^{a-1}\le i$. Adding $p^{a-1}$ to $m$ puts a single digit 1 in its trailing zero block. Doubling that digit produces no carry in odd base $p$, so the supply stays constant. Writing $m=p^a u$ gives $m'=p^{a-1}(pu+1)$, with valuation exactly $a-1$. Whenever the deficit remains at least two, this step supplies another strictly larger deficient term. Induction gives the cardinality bound. In particular, if every later term is a governor, a positive deficit must equal one.

**The first parameter for two failing primes.** The individual-shift barrier gives $p\le2i$ for every failing prime. Indeed, if $p>2i$ divides $m$, the same separated-digit calculation gives $s_p(n)=s_p(m)$ because $s_p(i)=0$, contradicting the demand at $m$. At $i=0$ no prime can fail. At $i=1$ only the prime $2$ can fail. At $i=2$ only $2$ and $3$ are possible, but $s_2(m+2)\le s_2(m)+s_2(2)=s_2(m)+1$, and the demand includes $v_2(2!)=1$ in addition to $v_2(m)$. This excludes $2$. Thus at most one prime can fail at any offset $i\le2$, even in longer windows. The $k=3$ witness below attains the first possible parameter.

## Explicit witnesses

| $k$ | Endpoint $n$ | All non-governors in $[n-k,n]$ | Failing primes and local demand versus supply |
|---|---:|---|---|
| 5 | 15,283,895,765 | 15,283,895,760 and 15,283,895,763 | At 3 the first term has $2>0$, the second $1>0$ |
| 3 | 45,512,673,283 | 45,512,673,280 | At 2 the term has $11>10$, and at 5 it has $1>0$ |

For the six-term window, $m=n-5$ has ternary expansion $1110110011100100110100_3$. Its two trailing zeros give $v_3(m)=2$, and doubling it creates no ternary carry. Adding five changes the last three digits from $100_3$ to $112_3$. Doubling the new endpoint produces three carries, exactly the total ternary demand of all six terms. The second failing term is $m+3$, as the proof predicts. The certificate proves a two-way classification of every term in this window and checks that the ternary deficit and the number of ternary failures both equal two. A full prime check covers 21 distinct primes in the window product. The presence of two non-governors places this example outside the one-non-governor scanner's selection criterion. [Lean certificate](lean/DeficitCounterexample.lean) · [Independent valuation table](evidence/independent-legendre.json)

For the four-term window, $m=n-3=2^{11}\cdot5\cdot193\cdot23029$. The other three terms are individually governors. The total window demand and endpoint supply agree at both exceptional primes, with 12 at $p=2$ and one at $p=5$. The complete product has 16 distinct prime divisors. This example refutes prime uniqueness under the restriction to exactly one non-governor. It leaves Dehorty's finite sample and minimal-witness results intact. [Lean certificate](lean/DoublePrimeCounterexample.lean) · [Independent valuation table](evidence/double-prime-independent-legendre.json)

### A single non-governor below 100 billion for $k=5$

Dehorty's report says the $k=5$ scan of 100 billion integers “found zero candidates.” There is a single-non-governor witness in that numerical range at $n=4,009,413,504$. Its sole non-governor is $m=n-5=4,009,413,499=7\cdot13\cdot37\cdot59\cdot20183$. Its local demand at seven is one and its local supply is zero. Every other term passes its own governor test. The full six-term product divides $B(n)$, with endpoint supply one at seven. These facts can be checked independently of the original scanner. The report gives no execution trace sufficient here to diagnose why it recorded no candidates. A single parameter value also leaves the proposed eventual threshold open. [Finite scan report](https://github.com/jdehorty/erdos396/blob/af4f36726b90aa3845167eb03403bfd01b71ec8a/docs/formal_verification_rationale.md#L248-L253) · [Lean certificate](lean/SingleSixCounterexample.lean) · [Valuation table](evidence/single-six-legendre.json)

## Reproduction and scope

Run the following commands in this directory with Python 3 and Lean's toolchain manager installed.

```sh
python verify.py
lake update
lake exe cache get
lake env lean lean/GovernorDeficit.lean
lake env lean lean/DeficitCounterexample.lean
lake env lean lean/DoublePrimeCounterexample.lean
lake env lean lean/SingleSixCounterexample.lean
```

The Python replay factors all window terms by trial division, computes all supplies by Legendre's factorial floor sums, and checks each row against the three independently prepared valuation tables. The Lean certificates use Mathlib's Kummer formula and exact prime-power divisibility. The general proof and all three numerical certificates were checked with Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. Their axiom audits list only `propext`, `Classical.choice` and `Quot.sound`. [General proof audit](evidence/GovernorDeficit.diagnostics.txt) · [Six-term audit](evidence/DeficitCounterexample.diagnostics.txt) · [Four-term audit](evidence/DoublePrimeCounterexample.diagnostics.txt) · [Finite-scan witness audit](evidence/SingleSixCounterexample.diagnostics.txt)

The question about unit deficits comes from Justin Dehorty's study of Erdős problem 396. Pomerance's individual-shift result supplies the earlier context for governor comparisons. The targeted searches, three certificates and structural proof in this package were developed with GPT-6.2 Astra via Codex. The searches imposed base-three digit restrictions for the first example and simultaneous binary and quinary deficits for the second. The third search imposed small base-seven digits on the deficient term. The stated examples carry no minimality claim for their numerical endpoints. Searches of the exact witness numbers and of problem-specific pull requests returned no earlier match at the time of preparation; broader priority remains open. The unrestricted existence question for every $k$ and the existence of a threshold beyond which every witness is a governor run remain open. [Original Erdős problem](https://www.erdosproblems.com/396) · [Dehorty's separate threshold proposal](https://github.com/jdehorty/erdos396/blob/af4f36726b90aa3845167eb03403bfd01b71ec8a/docs/formal_verification_rationale.md#L248-L253)
