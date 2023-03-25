# **Addition World**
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

https://github.com/China-USA-Mathematics-Research-Group/ChatGPT/blob/ef94e3555fec6a1e950ab6b75c8dc6f558e4ccc7/My%20attempt%20prove%20(a+b)+c=a+(b+c).pdf